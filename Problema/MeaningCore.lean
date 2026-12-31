import Problema.ReadingNamed
/-!
Core meanings and topic definitions for Problema. Independent of domain packs.
-/

noncomputable section
namespace Problema.Reading
variable [Parameters]

/-- What is asked about the rows of a rule. `shape` describes a set of solutions,
`cost` reads what is made least or greatest and `claim` what has to be proved. -/
def asked {X C : Type} [LE C] [Reverse C] (scope : Option (X → Prop)) (rule : X → Prop)
    (shape : Question X Ask.Shape) (cost : Data → Option (X → C))
    (claim : Data → Option (X → Prop)) : Request → Option Reference
  | .one => some ⟨X, X, ⟨scope, rule, .one⟩⟩
  | .unique => some ⟨X, X, ⟨scope, rule, .unique⟩⟩
  | .all => some ⟨X, X → Prop, ⟨scope, rule, .all⟩⟩
  | .count => some ⟨X, Option Nat, ⟨scope, rule, .count⟩⟩
  | .classify => some ⟨X, Ask.Shape, ⟨scope, rule, shape⟩⟩
  | .min c => (cost c).map fun f => ⟨X, X, ⟨scope, rule, .min f⟩⟩
  | .max c => (cost c).map fun f => ⟨X, X, ⟨scope, rule, .max f⟩⟩
  | .prove c => (claim c).map fun p => ⟨X, Unit, ⟨scope, rule, .prove p⟩⟩

/-- The text has to be the unknown `x`, which stands for `value`. -/
def onlyX {α : Type} (value : α) : Data → Option α
  | e!["var", "x"] => some value
  | _ => none

/-- The names of a question are different from each other. -/
def distinct : List Nat → Bool
  | [] => true
  | n :: ns => ns.all (fun m => Bool.not (Nat.beq n m)) && distinct ns

/-! ### Exact results -/

/-- The claim that no result is above a number. -/
def atMost : Data → Option (Rat → Prop)
  | e!["le", e!["var", "x"], b] =>
    (fraction b).map fun b x => b.any (fun y => decide (x ≤ y)) = true
  | _ => none

/-- The rows are the distinct defined results in the list. -/
def results (values : Values) : Request → Option Reference :=
  asked none (fun x => some x ∈ values) .classify (onlyX fun x => x) atMost

/-! ### One integer -/

/-- An expression in the integer `x`. -/
def formula : Data → Option (Int → Int)
  | e!["var", "x"] => some fun x => x
  | e!["mul", a, b] => do
    let f ← formula a; let g ← formula b
    some fun x => f x * g x
  | e!["mul", a, b, c] => do
    let f ← formula a; let g ← formula b; let h ← formula c
    some fun x => f x * g x * h x
  | e!["add", a, b, c] => do
    let f ← formula a; let g ← formula b; let h ← formula c
    some fun x => f x + g x + h x
  | a => (int a).map fun a _ => a
termination_by structural d => d

/-- A rule about the integer `x`. A power with a negative exponent is a unit fraction. -/
def integerRule : Data → Option (Int → Prop)
  | .bool true => some fun _ => True
  | e!["eq", e!["pow", a, m], n] => do
    let f ← formula a; let m ← int m; let n ← int n
    some fun x => if m < 0 then f x ^ m.natAbs * n = 1 else f x ^ m.natAbs = n
  | e!["eq", a, b] => do
    let f ← formula a; let g ← formula b
    some fun x => f x = g x
  | e!["le", a, b] => do
    let f ← formula a; let g ← formula b
    some fun x => f x ≤ g x
  | e!["and", p, q] => do
    let p ← integerRule p; let q ← integerRule q
    some fun x => p x ∧ q x
  | e!["or", p, q] => do
    let p ← integerRule p; let q ← integerRule q
    some fun x => p x ∨ q x
  | e!["except", p, q] => do
    let p ← integerRule p; let q ← integerRule q
    some fun x => p x ∧ ¬ q x
  | e!["not", p] => do
    let p ← integerRule p
    some fun x => ¬ p x
  | e!["shift", k, p] => do
    let k ← int k; let p ← integerRule p
    some fun x => p (x - k)
  | e!["reflect", p] => do
    let p ← integerRule p
    some fun x => p (-x)
  | _ => none
termination_by structural d => d

/-- The rows are the integers. -/
def integer (q : Statement) : Option Reference :=
  match q.scope with
  | .integer => (integerRule q.rule).bind fun p =>
    asked none p .classifyInt (onlyX fun x => x)
      (fun | e!["le", e!["var", "x"], b] => (int b).map fun b x => b ≥ x | _ => none) q.request
  | _ => none


/-! ### Named coordinates -/

/-- The rows have one value for each name. -/
def rowsOf {X : Type} (scope : Option (X → Prop)) (shape : Question X Ask.Shape)
    (names : List (Nat × Entry X)) (rule : Data) : Request → Option Reference :=
  let holds (d : Data) : Option (X → Prop) :=
    ((term names d).bind Entry.bit).map fun p r => p r = true
  fun request => (holds rule).bind fun p =>
    asked scope p shape (fun c => (term names c).bind Entry.integer) holds request

/-- Each name has a list of values or a range. -/
def domains (q : Statement) : Option Reference :=
  match q.scope with
  | .named ds => (choices ds).bind fun as =>
    let ns := as.map (·.name)
    if distinct ns then
      rowsOf (some (within as)) .classify (coordinates ns (as.map (·.kind)) fun r => r) q.rule
        q.request
    else none
  | _ => none

/-- Each name stands for any integer. -/
def integers (q : Statement) : Option Reference :=
  match q.scope with
  | .integers ns => (names ns).bind fun ns =>
    if distinct ns then
      rowsOf none .classifySize
        (coordinates (sorted ns) (Kind.integers ns) fun r : Row (Kind.integers ns) => r) q.rule
        q.request
    else none
  | _ => none

end Problema.Reading

namespace Problema
variable [Parameters]

/-- One subject of the dictionary: the word that its questions start with, and
what they mean. -/
structure Topic where
  word : Nat
  read : Statement → Option Reference

/-- The word that a question starts with. Questions with names start with the
word that declares them in JSON. -/
def Statement.topic (q : Statement) : Nat :=
  match q.scope with
  | .integer => w!"integer"
  | .ratio => w!"ratio"
  | .observe _ => w!"ratio"
  | .named _ => w!"domains"
  | .integers _ => w!"integers"
  | .booleans _ => w!"booleans"
  | .sets _ _ => w!"sets"
  | .result => Wording.head q.rule

namespace Topic

/-- The meaning of a question under one topic. -/
def meaning (t : Topic) (q : Statement) : Option Reference :=
  if q.topic = t.word then t.read q else none

/-- Questions about a list of exact results. -/
def family (word : Nat) (read : Items → Option Reading.Values) : Topic where
  word := word
  read q := match q.scope, q.rule with
    | .result, .list (.cons _ xs) => (read xs).bind fun values => Reading.results values q.request
    | _, _ => none

def integer : Topic := ⟨w!"integer", Reading.integer⟩
def domains : Topic := ⟨w!"domains", Reading.domains⟩
def integers : Topic := ⟨w!"integers", Reading.integers⟩
def values : Topic := family w!"values" (Reading.each Reading.fraction)

end Topic

omit [Parameters] in
theorem Topic.find {t : Topic} : (ts : List Topic) → (ts.map Topic.word).Nodup → t ∈ ts →
    ts.find? (fun u => u.word == t.word) = some t
  | [], _, h => nomatch h
  | u :: us, hd, h => by
    have hd := List.nodup_cons.mp hd
    by_cases e : u.word = t.word
    · have : t = u := by
        rcases List.mem_cons.mp h with h | h
        · exact h
        · exact (hd.1 (e ▸ List.mem_map_of_mem h)).elim
      simp [this]
    · have hu : t ∈ us := by
        rcases List.mem_cons.mp h with h | h
        · exact (e (h ▸ rfl)).elim
        · exact h
      simp [e, find us hd.2 hu]


end Problema
