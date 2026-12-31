import Problema.Composition
import Problema.Fractions

namespace Problema.Standard

namespace Rationals

open Fraction

structure Input where
  terms : List Term
  bound : Term

def reference (i : Input) : Spec Rat Rat :=
  ⟨none, fun x => ∃ t ∈ i.terms, t.denotes x, fun x => x,
    fun x => ∃ y, i.bound.denotes y ∧ x ≤ y, .finite⟩

def solve (d : Domain Rat) (b : Option Rat) : Engine Rat Rat :=
  let claim := upper b
  ⟨⟨none, d.holds, fun x => x, fun x => claim x = true, .finite⟩,
    d.choose, d.single, d.enumerate, d.cardinality, d.optimum fun x => x,
    d.optimum fun x => -x, d.checkAll claim, d.shape⟩

def run (i : Input) := solve (domain (i.terms.map Term.eval)) i.bound.eval

theorem composable : Composable reference run :=
  certify fun i => by
    unfold reference
    rw [Fraction.exact,show (fun x => ∃ y, i.bound.denotes y ∧ x ≤ y) =
      (fun x => upper i.bound.eval x = true) from funext fun x => propext (upper_exact _ x)]
    rfl

theorem complete : Complete reference run := composable.1

def values (xs : List (Option Rat)) (b : Option Rat) : Spec Rat Rat :=
  ⟨none, fun x => some x ∈ xs, fun x => x,
    fun x => ∃ y, b = some y ∧ x ≤ y, .finite⟩

theorem agree (xs ys : List (Option Rat)) (b : Option Rat) (h : xs = ys) :
    values xs b = (solve (domain ys) b).model := by
  unfold values
  rw [h, show (fun x => ∃ y, b = some y ∧ x ≤ y) =
    (fun x => upper b x = true) from by
      funext x; simp [upper,Option.any_eq_true]]
  rfl

end Rationals

end Problema.Standard
