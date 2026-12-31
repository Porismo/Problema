import Problema.Rationals
import Problema.Probability
import Problema.Moments
import Problema.Estimation

namespace Problema.Standard

namespace Events

open Probability Fraction

structure Input where
  weights : List (Option Rat)
  queries : List Query
  bound : Option Rat

def reference (i : Input) : Spec Rat Rat :=
  Rationals.values (reading i.weights i.queries) i.bound

def run (i : Input) := Rationals.solve (domain (Probability.solve i.weights i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Probability.exact i.weights i.queries)

theorem complete : Complete reference run := composable.1

end Events

namespace Moments

structure Input where
  weights : Moment.Column
  queries : List Moment.Query
  bound : Option Rat

def reference (i : Input) : Spec Rat Rat :=
  Rationals.values (Moment.reading i.weights i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Moment.solve i.weights i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Moment.exact i.weights i.queries)

theorem complete : Complete reference run := composable.1

end Moments

namespace Estimators

structure Input where
  design : Estimation.Design
  queries : List Estimation.Query
  bound : Option Rat

def reference (i : Input) : Spec Rat Rat :=
  let xs := Estimation.reading i.design i.queries
  { Rationals.values xs i.bound with rule := Estimation.denotes i.design i.queries }

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Estimation.solve i.design i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => by
    unfold reference
    rw [show Estimation.denotes i.design i.queries =
      (fun z => some z ∈ Estimation.reading i.design i.queries) from
        funext fun z => propext (Estimation.identified _ _ z).symm]
    exact Rationals.agree _ _ i.bound (Estimation.exact i.design i.queries)

theorem complete : Complete reference run := composable.1

end Estimators

end Problema.Standard
