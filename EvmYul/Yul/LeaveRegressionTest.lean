import EvmYul.Yul.Interpreter
import EvmYul.Yul.YulNotation

/-!
# Regression proofs for Yul `.Block` `.Checkpoint` short-circuiting (`leave`, `break`, `continue`)

Verifies that:
1. `exec` on `.Block` short-circuits immediately upon `.Checkpoint (.Leave ..)` so trailing
   statements (including `revert(0, 0)` or `return(0, 32)`) never execute after `leave`.
2. Calling a Yul function that hits `leave` before assigning its return variable returns `0`
   (Yul spec zero-initialization) rather than reverting or panicking.
3. `.For` loop `break` and `continue` checkpoints are still properly revived by `loop` without
   leaking out of the loop into subsequent statements.
-/

namespace EvmYul.Yul.LeaveRegressionTest

open EvmYul EvmYul.Yul EvmYul.Yul.Ast

theorem switch_selected (fuel : Nat) (cond : Expr) (branches : List (Literal × List Stmt))
    (fallback body : List Stmt) (contract : Option YulContract) (shared : SharedState .Yul)
    (store : VarStore) (next : State) (value tag : Literal)
    (heval : eval fuel cond contract (.Ok shared store) = .ok (next, value))
    (hmatch : branches.find? (fun branch => branch.1 == value) = some (tag, body)) :
    exec (fuel + 1) (.Switch cond branches fallback) contract (.Ok shared store) =
      exec fuel (.Block body) contract next := by
  simp only [exec, heval, hmatch]

theorem loop_leave (fuel : Nat) (cond : Expr) (post body : List Stmt)
    (contract : Option YulContract) (shared final : SharedState .Yul)
    (store saved : VarStore) (next : State) (value : Literal)
    (heval : eval fuel cond contract (.Ok shared store) = .ok (next, value))
    (htrue : value ≠ ⟨0⟩)
    (hbody : exec fuel (.Block body) contract next = .ok (.Checkpoint (.Leave final saved))) :
    loop (fuel + 2) cond post body contract (.Ok shared store) =
      .ok (.Checkpoint (.Leave final saved)) := by
  simp only [loop, State.mkOk, heval, htrue, ↓reduceIte, hbody, State.overwrite?]

theorem call_leave (fuel : Nat) (args : List Literal) (name : YulFunctionName)
    (shared final : SharedState .Yul) (store saved : VarStore) (account : Account .Yul)
    (fn : FunctionDefinition) (contract : Option YulContract)
    (haccount : shared.accountMap.get? shared.executionEnv.codeOwner = some account)
    (hfn : (contract.getD account.code).functions.lookup name = some fn)
    (hbody : exec fuel (.Block fn.body) contract
      ((State.Ok shared store).initcall (fn.rets ++ fn.params)
        (fn.rets.map (fun _ => ⟨0⟩) ++ args)).mkOk = .ok (.Checkpoint (.Leave final saved))) :
    call (fuel + 1) args (some name) contract (.Ok shared store) =
      .ok (.Ok final store, fn.rets.map (State.Ok final saved).lookup!) := by
  simp only [call, State.sharedState, State.executionEnv, haccount, hfn, hbody]
  rfl

/-- Executing any statement on an already-checkpointed state preserves the checkpoint. -/
theorem exec_checkpoint (fuel : Nat) (stmt : Stmt) (codeOverride : Option YulContract) (j : Jump) :
    exec (fuel + 1) stmt codeOverride (.Checkpoint j) = .ok (.Checkpoint j) := by
  simp only [exec]

/-- Executing a block whose head produces `.Checkpoint j` short-circuits the tail immediately. -/
theorem exec_block_short_circuit_checkpoint
    (fuel : Nat) (head : Stmt) (tail : List Stmt) (codeOverride : Option YulContract)
    (s : State) (j : Jump)
    (hHead : exec fuel head codeOverride s = .ok (.Checkpoint j))
    (hs : ∀ j', s ≠ .Checkpoint j') :
    exec (fuel + 1) (.Block (head :: tail)) codeOverride s = .ok (.Checkpoint j) := by
  cases s with
  | OutOfFuel =>
      simp only [exec, hHead]
  | Checkpoint j' =>
      exact absurd rfl (hs j')
  | Ok sh st =>
      simp only [exec, hHead]

/-- Helper state with a single contract at `Inhabited.default` owner running `c`. -/
private def mkTestState (c : YulContract) : State :=
  let owner : AccountAddress := Inhabited.default
  let acct : Account .Yul := { (Inhabited.default : Account .Yul) with code := c }
  let shared : SharedState .Yul :=
    { (Inhabited.default : SharedState .Yul) with
      accountMap := (Inhabited.default : AccountMap .Yul).insert owner acct
      executionEnv := { (Inhabited.default : ExecutionEnv .Yul) with codeOwner := owner, code := c } }
  .Ok shared Inhabited.default

/-- Contract where `f(x)` assigns `r := 7`, executes `leave`, and is followed by `revert(0, 0)`. -/
private def leaveBeforeRevertContract : YulContract where
  dispatcher := .Block []
  functions :=
    (∅ : Finmap (fun (_ : YulFunctionName) ↦ FunctionDefinition)).insert "f"
      (.Def ["x"] ["r"] [
        .Let ["r"] (some (.Lit (.ofNat 7))),
        .If (.Var "x") [.Leave],
        .ExprStmtCall (.Call (.inl .REVERT) [.Lit (.ofNat 0), .Lit (.ofNat 0)])
      ])

-- Regression: `leave` inside `if` short-circuits the trailing `revert(0, 0)` and returns `[7]`.
#guard
  match call 20 [.ofNat 1] (some "f") none (mkTestState leaveBeforeRevertContract) with
  | .ok (_, rets) => rets == [.ofNat 7]
  | .error _ => false

/-- Contract where `g()` executes `leave` before assigning `r` (must zero-initialize `r` to `0`). -/
private def leaveUninitializedRetContract : YulContract where
  dispatcher := .Block []
  functions :=
    (∅ : Finmap (fun (_ : YulFunctionName) ↦ FunctionDefinition)).insert "g"
      (.Def [] ["r"] [
        .Leave,
        .Let ["r"] (some (.Lit (.ofNat 99)))
      ])

-- Regression: early `leave` returns zero-initialized return variable `[0]`.
#guard
  match call 20 [] (some "g") none (mkTestState leaveUninitializedRetContract) with
  | .ok (_, rets) => rets == [.ofNat 0]
  | .error _ => false

/-- Contract with a `.For` loop exercising both `continue` (skipping a `revert` in body while running `post`)
    and `break` (exiting at `i == 3`, then running a post-loop statement `acc := acc + 100`). -/
private def forBreakContinueContract : YulContract where
  dispatcher := .Block []
  functions :=
    (∅ : Finmap (fun (_ : YulFunctionName) ↦ FunctionDefinition)).insert "loopTest"
      (.Def [] ["acc"] [
        .Let ["i"] (some (.Lit (.ofNat 0))),
        .For (.Call (.inl .LT) [.Var "i", .Lit (.ofNat 10)])
          [.Let ["i"] (some (.Call (.inl .ADD) [.Var "i", .Lit (.ofNat 1)]))]
          [
            .If (.Call (.inl .EQ) [.Var "i", .Lit (.ofNat 3)]) [.Break],
            .If (.Call (.inl .EQ) [.Var "i", .Lit (.ofNat 1)])
              [.Continue, .ExprStmtCall (.Call (.inl .REVERT) [.Lit (.ofNat 0), .Lit (.ofNat 0)])],
            .Let ["acc"] (some (.Call (.inl .ADD) [.Var "acc", .Lit (.ofNat 10)]))
          ],
        .Let ["acc"] (some (.Call (.inl .ADD) [.Var "acc", .Lit (.ofNat 100)]))
      ])

-- Regression: `i = 0` adds `10`, `i = 1` continues (skipping `revert` and `+10`),
-- `i = 2` adds `10`, `i = 3` breaks, and post-loop adds `100` -> `acc = 120`.
#guard
  match call 80 [] (some "loopTest") none (mkTestState forBreakContinueContract) with
  | .ok (_, rets) => rets == [.ofNat 120]
  | .error _ => false

private def revertStmt : Stmt :=
  .ExprStmtCall (.Call (.inl .REVERT) [.Lit (.ofNat 0), .Lit (.ofNat 0)])

private def loopLeaveContract : YulContract where
  dispatcher := .Block []
  functions :=
    (∅ : Finmap (fun (_ : YulFunctionName) ↦ FunctionDefinition)).insert "early"
      (.Def [] ["result"] [
        .For (.Lit (.ofNat 1)) [revertStmt] [.Leave, revertStmt],
        revertStmt
      ])

#guard match call 20 [] (some "early") none (mkTestState loopLeaveContract) with
  | .ok (_, rets) => rets == [.ofNat 0]
  | _ => false

private def switchContract : YulContract where
  dispatcher := .Block []
  functions :=
    (∅ : Finmap (fun (_ : YulFunctionName) ↦ FunctionDefinition)).insert "select"
      (.Def ["input"] ["result"] [
        .Switch (.Var "input") [
          (.ofNat 0, [revertStmt]),
          (.ofNat 1, [.Let ["result"] (some (.Lit (.ofNat 7))), .Leave]),
          (.ofNat 2, [.Switch (.Var "input") [(.ofNat 2, [.Leave])] [revertStmt]])
        ] [revertStmt],
        revertStmt
      ])

private def switchResult (input : Nat) :=
  call 40 [.ofNat input] (some "select") none (mkTestState switchContract)

#guard match switchResult 1 with
  | .ok (_, rets) => rets == [.ofNat 7]
  | _ => false

#guard match switchResult 2 with
  | .ok (_, rets) => rets == [.ofNat 0]
  | _ => false

#guard [0, 3].all fun input =>
  match switchResult input with
  | .error (.Revert bytes) => bytes.size == 0
  | _ => false

private def unmatchedSwitch : YulContract where
  dispatcher := <s { switch 2 case 1 { mstore(0, 1) } revert(0, 0) } >
  functions := ∅

#guard match callDispatcher 40 none (mkTestState unmatchedSwitch) with
  | .error (.Revert bytes) => bytes.size == 0
  | _ => false

private def loopSwitch : YulContract where
  dispatcher := <s {
    for {} 1 {} {
      switch 2 case 1 { break }
      revert(0, 0)
    }
  } >
  functions := ∅

#guard match callDispatcher 40 none (mkTestState loopSwitch) with
  | .error (.Revert bytes) => bytes.size == 0
  | _ => false

end EvmYul.Yul.LeaveRegressionTest
