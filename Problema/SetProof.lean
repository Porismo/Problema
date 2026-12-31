import Lean.Elab.Tactic.Basic
/- Elaboration of a large equality between a circuit and a grid predicate
   can expand shared subterms many times. Assign `Eq.refl` directly so the
   kernel checks the equality once in the declaration (and Nanoda checks its
   export), avoiding a duplicate elaboration-time `Kernel.isDefEq` pass. -/
open Lean Elab Tactic in
elab "set_rfl" : tactic => liftMetaTactic fun goal => goal.withContext do
  let some (_, lhs, rhs) := (← instantiateMVars (← goal.getType)).eq? |
    throwError "expected equality"
  if lhs.hasMVar || rhs.hasMVar then throwError "expected fully specified set expressions"
  goal.assign (← Meta.mkEqRefl lhs)
  return []
