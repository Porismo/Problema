import Problema.MeaningCore
import Problema.Ratios
import Problema.Proportions

noncomputable section
namespace Problema.Reading
variable [Parameters]

/-! ### Ratios of one rational number -/

/-- The numbers a and b of `a*x + b`. -/
def line : Data → Option (Option Rat × Option Rat)
  | e!["add", e!["var", "x"], b] => do some (some (Rat.ofInt 1), ← fraction b)
  | e!["add", e!["mul", a, e!["var", "x"]], b] => do some (← fraction a, ← fraction b)
  | e!["var", "x"] => some (some (Rat.ofInt 1), some (Rat.ofInt 0))
  | e!["mul", a, e!["var", "x"]] => do some (← fraction a, some (Rat.ofInt 0))
  | b => do some (some (Rat.ofInt 0), ← fraction b)

/-- The divisor is not zero and the ratio of the lines has the value r. -/
def proportion (a b c d r : Option Rat) (x : Rat) : Bool :=
  a.any fun a => b.any fun b => c.any fun c => d.any fun d => r.any fun r =>
    decide (c * x + d ≠ 0 ∧ (a * x + b) / (c * x + d) = r)

/-- A rule about ratios. -/
def ratioRule : Data → Option (Rat → Bool)
  | e!["eq", e!["div", m, n], r] => do
    let (a, b) ← line m; let (c, d) ← line n; let r ← fraction r
    some (proportion a b c d r)
  | e!["and", p, q] => do
    let p ← ratioRule p; let q ← ratioRule q
    some fun x => p x && q x
  | e!["or", p, q] => do
    let p ← ratioRule p; let q ← ratioRule q
    some fun x => p x || q x
  | _ => none
termination_by structural d => d

/-! ### Several rational unknowns and an observed quantity -/

/-- The name of `["var", name]`: nothing if it is not a word. -/
def varName : Data → Option (List Nat)
  | e!["var", .word n] => some [n]
  | e!["var", _] => some []
  | _ => none

mutual
/-- The names of the variables in an expression, as they are met. -/
def varNames : Data → List Nat
  | .list (.cons t args) =>
    match varName (.list (.cons t args)) with
    | some ns => ns
    | none => namesOf args
  | _ => []
def namesOf : Items → List Nat
  | .nil => []
  | .cons x xs => varNames x ++ namesOf xs
end

/-- Put a name into a list of distinct names in dictionary order. -/
def insertName (n : Nat) : List Nat → List Nat
  | [] => [n]
  | m :: ms =>
    if n = m then m :: ms
    else if Word.before (Word.bytes n) (Word.bytes m) then n :: m :: ms
    else m :: insertName n ms

/-- The unknowns: the distinct names in dictionary order. -/
def unknowns (ns : List Nat) : List Nat := ns.foldr insertName []

def placeOf (n : Nat) : List Nat → Option Nat
  | [] => none
  | m :: ms => if n = m then some 0 else (placeOf n ms).map (· + 1)

/-- An expression without variables. -/
def known (d : Data) : Bool := (varNames d).isEmpty

def addTerms : List (Option Data) → List (Option Data) → List (Option Data) :=
  List.zipWith fun t u => match t, u with
    | some t, some u => some e!["add", t, u]
    | t, u => t.or u

def subTerms : List (Option Data) → List (Option Data) → List (Option Data) :=
  List.zipWith fun t u => match t, u with
    | some t, some u => some e!["sub", t, u]
    | none, some u => some e!["neg", u]
    | t, none => t

def scaleTerms (f : Data → Data) (ts : List (Option Data)) : List (Option Data) :=
  ts.map fun t => t.map f

mutual
/-- The coefficient of each unknown and then the constant of an affine
expression, as expressions in the numbers of the question. -/
def linear (us : List Nat) (d : Data) : Option (List (Option Data)) :=
  if known d then some (List.replicate us.length none ++ [some d]) else
  match d with
  | e!["var", .word u] =>
    (placeOf u us).map fun i => (List.replicate (us.length + 1) none).set i (some (.int 1))
  | e!["add", a, b | rest] => do linearSum us (← linear us a) (.cons b rest)
  | e!["sub", a, b] => do some (subTerms (← linear us a) (← linear us b))
  | e!["neg", a] => do some (scaleTerms (fun t => e!["neg", t]) (← linear us a))
  | e!["mul", c, a] =>
    if known c then do some (scaleTerms (fun t => e!["mul", c, t]) (← linear us a))
    else if known a then do some (scaleTerms (fun t => e!["mul", t, a]) (← linear us c))
    else none
  | e!["div", a, c] =>
    if known c then do some (scaleTerms (fun t => e!["div", t, c]) (← linear us a)) else none
  | _ => none
def linearSum (us : List Nat) (ts : List (Option Data)) : Items → Option (List (Option Data))
  | .nil => some ts
  | .cons b rest => do linearSum us (addTerms ts (← linear us b)) rest
end

def coefficients : List (Option Data) → Option (List (Option Rat))
  | [] => some []
  | t :: ts => do some ((← fraction (t.getD (.int 0))) :: (← coefficients ts))

/-- An affine quantity in the unknowns. -/
def affine (us : List Nat) (d : Data) : Option Proportion.Affine := do
  let cs ← coefficients (← linear us d)
  some ⟨cs.dropLast, ← cs.getLast?⟩

/-- A rule about ratios of affine quantities. -/
def proportionRule (us : List Nat) : Data → Option Proportion.Formula
  | e!["and", p, q] => do some (.both (← proportionRule us p) (← proportionRule us q))
  | e!["or", p, q] => do some (.either (← proportionRule us p) (← proportionRule us q))
  | e!["eq", e!["div", m, n], r] => do some (.ratio (← affine us m) (← affine us n) (← fraction r))
  | _ => none
termination_by structural d => d

/-- The rule and the observed quantity, in the unknowns that either names. -/
def proportions (rule o : Data) : Option Proportion.Problem := do
  let us := unknowns (varNames rule ++ varNames o)
  some ⟨us.length, ← proportionRule us rule, ← affine us o⟩

/-- The rows are the rational numbers. -/
def ratio (q : Statement) : Option Reference :=
  match q.scope with
  | .ratio => (ratioRule q.rule).bind fun p =>
    asked none (fun x => p x = true) .classifySize (onlyX fun x => x) atMost q.request
  | .observe o => (proportions q.rule o).bind fun p =>
    asked none (fun x => p.holds x) .classifySize (onlyX fun x => x) atMost q.request
  | _ => none


end Problema.Reading

namespace Problema.Topic
variable [Parameters]
def ratio : Topic := ⟨w!"ratio", Reading.ratio⟩
end Problema.Topic
