import Problema.Reading
import Problema.CountingSieve
import Problema.Quantified
/-!
The dictionary for combinatorial sieves and finite-domain first-order logic.
-/

noncomputable section
namespace Problema.Reading
variable [Parameters]

/-! ### Words and injections that hit a number of groups -/

def countingQuery : Data → Option Counting.Query
  | e!["words", n, t] => do some ⟨.words, ← nat n, ← fraction t⟩
  | e!["injections", n, t] => do some ⟨.injections, ← nat n, ← fraction t⟩
  | _ => none

def counting : Items → Option Values
  | i![m, e!["groups" | gs] | qs] => do
    some (Counting.reading (← fraction m) (← each (column w!"labels") gs)
      (← each countingQuery qs))
  | _ => none


/-! ### Quantifiers over a finite domain -/

def cell : Data → Option Quantified.Cell
  | e!["hole"] => some .hole
  | x => do some (.fixed (← fraction x))

/-- A relation on n individuals: its arity and one cell for each tuple. -/
def relationTable (n : Nat) : Data → Option (Quantified.Table n)
  | e!["relation", a | xs] => do
    let a ← nat a
    let cells ← each cell xs
    if h : cells.length = n ^ a then some ⟨a, cells, h⟩ else none
  | _ => none

/-- An individual, or the variable of the k-th quantifier outwards. -/
def argument (n d : Nat) : Data → Option (Quantified.Term n d)
  | e!["bound", k] => do some (.bound (← place d k))
  | x => do some (.point (← place n x))

/-- A formula with d free variables. -/
def sentence (n : Nat) (s : List Nat) : Data → (d : Nat) → Option (Quantified.Formula n s d)
  | .bool b, _ => some (.literal b)
  | e!["eq", x, y], d => do some (.equal (← argument n d x) (← argument n d y))
  | e!["atom", r | xs], d => do
    let r ← place s.length r
    let xs ← each (argument n d) xs
    if h : xs.length = s.get r then some (.atom r xs h) else none
  | e!["forall", p], d => do some (.univ (← sentence n s p (d + 1)))
  | e!["exists", p], d => do some (.ex (← sentence n s p (d + 1)))
  | e!["not", p], d => do some (.neg (← sentence n s p d))
  | e!["implies", p, q], d => do some (.imp (← sentence n s p d) (← sentence n s q d))
  | e!["iff", p, q], d => do some (.equiv (← sentence n s p d) (← sentence n s q d))
  | e!["and", p, q], d => do some (.conj (← sentence n s p d) (← sentence n s q d))
  | e!["or", p, q], d => do some (.disj (← sentence n s p d) (← sentence n s q d))
  | _, _ => none
termination_by structural d => d

def quantifiedQuery (n : Nat) (s : List Nat) : Data → Option (Quantified.Query n s)
  | e!["models", p] => do some (.models (← sentence n s p 0))
  | e!["number", p] => do some (.number (← sentence n s p 0))
  | e!["possible", p] => do some (.possible (← sentence n s p 0))
  | e!["entails", p] => do some (.entails (← sentence n s p 0))
  | e!["witnesses", p] => do some (.witnesses (← sentence n s p 1))
  | e!["forced", p] => do some (.forced (← sentence n s p 1))
  | _ => none

def quantified : Items → Option Values
  | i![n, e!["tables" | ts], e!["theory" | ps] | qs] => do
    let n ← nat n
    let ts ← each (relationTable n) ts
    some (Quantified.reading n ts (← each (fun p => sentence n (Quantified.signature ts) p 0) ps)
      (← each (quantifiedQuery n (Quantified.signature ts)) qs))
  | _ => none


end Problema.Reading
