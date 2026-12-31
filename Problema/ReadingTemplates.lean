import Problema.Reading
import Problema.Walks
import Problema.Induction
import Problema.Conjecture
import Problema.Runs
/-!
The dictionary for graph walks, reserve processes, inductive definitions and Horn theories.
-/

noncomputable section
namespace Problema.Reading
variable [Parameters]

/-! ### Walks in a graph -/

/-- A move from one node to another, and its cost. -/
def walksMove : Data → Option (Walks.Move (Option Rat))
  | e!["move", a, b, c] => do some ⟨← int a, ← int b, ← fraction c⟩
  | _ => none

def walksQuery : Data → Option Walks.Query
  | e!["count"] => some .count
  | e!["least"] => some .least
  | e!["greatest"] => some .greatest
  | e!["cheapest"] => some .cheapest
  | e!["dearest"] => some .dearest
  | e!["cost", r] => do some (.cost (← int r))
  | e!["step", r, i] => do some (.step (← int r) (← int i))
  | _ => none

/-- After the moves and the end nodes come the start and the number of moves of a walk. -/
def walks : Items → Option Values
  | i![e!["moves" | ms], e!["ends" | es], s, k | qs] => do
    some (Walks.reading (← each walksMove ms) (← each int es) (← int s) (← int k)
      (← each walksQuery qs))
  | _ => none


/-! ### Inductive definitions -/

/-- A conclusion with its premises. A rule with a guard is active if the guard is positive. -/
def inductionRule (n : Nat) : Data → Option (Induction.Rule (Fin n))
  | e!["rule", x, b] => do some ⟨← place n x, ← places n w!"premises" b, true⟩
  | e!["rule", x, b, g] => do
    let g ← fraction g
    some ⟨← place n x, ← places n w!"premises" b, g.any fun y => decide (0 < y)⟩
  | _ => none

attribute [-instance] Fin.instLinearOrderPackage in
/-- A list of atoms, or the atoms with a positive value. -/
def predicate (n : Nat) : Data → Option (Fin n → Bool)
  | e!["atoms" | xs] => do let xs ← each (place n) xs; some fun i => xs.contains i
  | e!["positive", v] => do
    let v ← numbers n w!"values" v
    some fun i => (v[i.val]?.join).any fun y => decide (0 < y)
  | _ => none

def inductionQuery (n : Nat) : Data → Option (Induction.Query n)
  | e!["members"] => some .members
  | e!["size"] => some .size
  | e!["project", v] => do some (.project (← numbers n w!"values" v))
  | e!["derivable", x] => do some (.derivable (← place n x))
  | e!["invariant", p] => do some (.invariant (← predicate n p))
  | e!["closed", p] => do some (.closed (← predicate n p))
  | e!["fixed", p] => do some (.fixed (← predicate n p))
  | e!["proof", x, s] => do some (.proof (← place n x) (← places n w!"steps" s))
  | _ => none

def induction : Items → Option Values
  | i![e!["rules", n | rs] | qs] => do
    let n ← nat n
    some (Induction.reading n (← each (inductionRule n) rs) (← each (inductionQuery n) qs))
  | _ => none

/-! ### Horn theories -/

/-- A weight, a conclusion and the premises. -/
def horn (n : Nat) : Data → Option (Conjecture.Rule n)
  | e!["horn", w, h | xs] => do some ⟨← fraction w, ← place n h, ← each (place n) xs⟩
  | _ => none

def conjecturesQuery (n : Nat) : Data → Option (Conjecture.Query n)
  | e!["theorems", a] => do some (.theorems (← places n w!"given" a))
  | e!["explain", a, t] => do some (.explain (← places n w!"given" a) (← place n t))
  | e!["follows", a, t] => do some (.follows (← places n w!"given" a) (← place n t))
  | e!["height", a, t] => do some (.height (← places n w!"given" a) (← place n t))
  | e!["refute", a, t] => do some (.refute (← places n w!"given" a) (← place n t))
  | _ => none

def conjectures : Items → Option Values
  | i![n, e!["theory" | rs] | qs] => do
    let n ← nat n
    some (Conjecture.reading n (← each (horn n) rs) (← each (conjecturesQuery n) qs))
  | _ => none

/-! ### Processes with a reserve -/

/-- Two nodes, what the step takes and what it gives. -/
def runsStep : Data → Option (Option Runs.Step)
  | e!["step", a, b, t, g] => do some (Runs.step (← nat a) (← nat b) (← int t) (← int g))
  | _ => none

def runsQuery : Data → Option Runs.Query
  | e!["endless", s, n] => do some (.endless (← nat s) (Runs.amount (← int n)))
  | e!["least", s] => do some (.least (← nat s))
  | _ => none

/-- The steps and at least one query. -/
def runs : Items → Option Values
  | i![e!["steps" | ss], q | qs] => do
    some (Runs.reading (← each runsStep ss) (← each runsQuery (.cons q qs)))
  | _ => none


end Problema.Reading
