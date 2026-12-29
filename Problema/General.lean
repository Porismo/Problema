import Problema.Meaning
/-!
One language for all questions. A question names its unknowns, gives each of them
a domain and states a rule. Domains, rules, costs and claims are expressions. An
expression has a value for given names, or no value. The result of a mathematical
family and the answer to a question about other unknowns are values too, so they
can stand wherever a value can.

This file says what a question means. It uses no algorithm. `Problema.Compute`
calculates, and proves that it finds these values.
-/

namespace Problema.General

/-- An exact number, a truth value or a label. `ratio` is only for numbers that are
not integers, so that every number has one form. -/
inductive Value where
  | int (i : Int)
  | ratio (q : Rat)
  | bit (b : Bool)
  | word (w : Nat)
  deriving DecidableEq

namespace Value

def number (q : Rat) : Value := if q.den = 1 then .int q.num else .ratio q

def rational : Value → Option Rat
  | .int i => some i
  | .ratio q => some q
  | _ => none

end Value

/-- The values of the names. -/
abbrev Env := List (Nat × Value)

/-- The value of an expression depends on the names. It can be undefined. -/
abbrev Fun := Env → Option Value

/-! ### Operators -/

/-- Integers are calculated as integers and other numbers as fractions. -/
def calculate (whole : Int → Int → Int) (exact : Rat → Rat → Rat) : Value → Value → Option Value
  | .int a, .int b => some (.int (whole a b))
  | a, b => a.rational.bind fun a => b.rational.map fun b => .number (exact a b)

def compare (whole : Int → Int → Bool) (exact : Rat → Rat → Bool) : Value → Value → Option Value
  | .int a, .int b => some (.bit (whole a b))
  | a, b => a.rational.bind fun a => b.rational.map fun b => .bit (exact a b)

def divide (a b : Value) : Option Value :=
  a.rational.bind fun a => b.rational.bind fun b => if b = 0 then none else some (.number (a / b))

/-- The remainder from 0 up to the size of the divisor. -/
def modulo : Value → Value → Option Value
  | .int a, .int b => if b = 0 then none else some (.int (Int.emod a b))
  | _, _ => none

def power : Value → Value → Option Value
  | a, .int (.ofNat n) => a.rational.map fun a => .number (a ^ n)
  | a, .int (.negSucc n) =>
    a.rational.bind fun a => if a = 0 then none else some (.number (a ^ (n + 1))⁻¹)
  | _, _ => none

/-- Round down to an integer. -/
def floor (a : Value) : Option Value := a.rational.map fun a => .int a.floor

def negate : Value → Option Value
  | .int a => some (.int (-a))
  | .ratio a => some (.ratio (-a))
  | _ => none

def absolute : Value → Option Value
  | .int a => some (.int a.natAbs)
  | .ratio a => some (.ratio a.abs)
  | _ => none

def opposite : Value → Option Value
  | .bit a => some (.bit !a)
  | _ => none

/-- An operation on two values is undefined if one of them is. -/
def strict (op : Value → Value → Option Value) (a b : Option Value) : Option Value :=
  a.bind fun a => b.bind fun b => op a b

/-- `and`: false as soon as one part is false, even if the other part is undefined. -/
def both : Option Value → Option Value → Option Value
  | some (.bit true), some (.bit b) => some (.bit b)
  | some (.bit false), _ => some (.bit false)
  | _, some (.bit false) => some (.bit false)
  | _, _ => none

/-- `or`: true as soon as one part is true, even if the other part is undefined. -/
def either : Option Value → Option Value → Option Value
  | some (.bit false), some (.bit b) => some (.bit b)
  | some (.bit true), _ => some (.bit true)
  | _, some (.bit true) => some (.bit true)
  | _, _ => none

/-- An operator with one argument. -/
def unary (op : Value → Option Value) : List Fun → Option Fun
  | [f] => some fun r => (f r).bind op
  | _ => none

/-- An operator with two arguments. -/
def binary (op : Option Value → Option Value → Option Value) : List Fun → Option Fun
  | [f, g] => some fun r => op (f r) (g r)
  | _ => none

/-- An operator between two or more arguments, from the left as in `((a + b) + c)`. -/
def chain (op : Option Value → Option Value → Option Value) : List Fun → Option Fun
  | f :: g :: fs => some ((g :: fs).foldl (fun f g r => op (f r) (g r)) f)
  | _ => none

/-- The part that the condition selects. The other part can be undefined. -/
def select : List Fun → Option Fun
  | [c, f, g] => some fun r =>
    match c r with
    | some (.bit true) => f r
    | some (.bit false) => g r
    | _ => none
  | _ => none

/-- The value if the condition is true. -/
def guard : List Fun → Option Fun
  | [c, f] => some fun r => if c r = some (.bit true) then f r else none
  | _ => none

/-- The values of several expressions, if all of them have one. -/
def values : List Fun → Env → Option (List Value)
  | [], _ => some []
  | f :: fs, r => (f r).bind fun v => (values fs r).map fun vs => v :: vs

/-- The values differ from each other. -/
def distinct (fs : List Fun) : Option Fun :=
  some fun r => (values fs r).map fun vs => .bit (decide vs.Nodup)

def operators : List (Nat × (List Fun → Option Fun)) := [
  (w!"add", chain (strict (calculate Int.add Rat.add))),
  (w!"mul", chain (strict (calculate Int.mul Rat.mul))),
  (w!"sub", binary (strict (calculate Int.sub Rat.sub))),
  (w!"div", binary (strict divide)),
  (w!"mod", binary (strict modulo)),
  (w!"pow", binary (strict power)),
  (w!"min", binary (strict (calculate min min))),
  (w!"max", binary (strict (calculate max max))),
  (w!"neg", unary negate),
  (w!"abs", unary absolute),
  (w!"floor", unary floor),
  (w!"eq", binary (strict fun a b => some (.bit (decide (a = b))))),
  (w!"ne", binary (strict fun a b => some (.bit !(decide (a = b))))),
  (w!"le", binary (strict (compare (fun a b => decide (a ≤ b)) fun a b => decide (a ≤ b)))),
  (w!"lt", binary (strict (compare (fun a b => decide (a < b)) fun a b => decide (a < b)))),
  (w!"ge", binary (strict (compare (fun a b => decide (b ≤ a)) fun a b => decide (b ≤ a)))),
  (w!"gt", binary (strict (compare (fun a b => decide (b < a)) fun a b => decide (b < a)))),
  (w!"distinct", distinct),
  (w!"not", unary opposite),
  (w!"and", chain both),
  (w!"or", chain either),
  (w!"implies", binary fun a b => either (a.bind opposite) b),
  (w!"if", select),
  (w!"when", guard)]

/-- A row of a table: numbers, truth values and labels. -/
def cells : Items → Option (List Value)
  | .nil => some []
  | .cons (.int i) xs => (cells xs).map fun vs => .int i :: vs
  | .cons (.bool b) xs => (cells xs).map fun vs => .bit b :: vs
  | .cons (.word w) xs => (cells xs).map fun vs => .word w :: vs
  | _ => none

/-- The rows of a table. -/
def rows : Items → Option (List (List Value))
  | .nil => some []
  | .cons (.list xs) ys => (cells xs).bind fun vs => (rows ys).map fun vss => vs :: vss
  | _ => none

/-- The values of the expressions are a row of the table. -/
def table (fs : List Fun) (rs : List (List Value)) : Fun :=
  fun r => (values fs r).map fun vs => .bit (decide (vs ∈ rs))

/-! ### Families -/

/-- A family of mathematical questions. `read` gives the results by definition and
`run` computes them. A result can be undefined. -/
structure Family where
  word : Nat
  read : Items → Option Reading.Values
  run : Items → Option Reading.Values
  exact : read = run

/-- A value as it is written in a question. -/
def Value.data : Value → Data
  | .int i => .int i
  | .ratio q => e!["div", .int q.num, .int q.den]
  | .bit b => .bool b
  | .word w => .word w

/-- The name in `["var", name]`. -/
def name : Items → Option Nat
  | i![.word w!"var", .word n] => some n
  | _ => none

mutual
/-- Write the values of the names into the arguments of a family. -/
def fill (r : Env) : Data → Option Data
  | .list xs =>
    match name xs with
    | some n => (r.lookup n).map Value.data
    | none => (fills r xs).map .list
  | d => some d
def fills (r : Env) : Items → Option Items
  | .nil => some .nil
  | .cons x xs => (fill r x).bind fun x => (fills r xs).map fun xs => .cons x xs
end

mutual
/-- The names that an expression mentions, including those of its inner questions. -/
def mentions : Data → List Nat
  | .list xs =>
    match name xs with
    | some n => [n]
    | none => mentioned xs
  | .object fs => mentionedIn fs
  | _ => []
def mentioned : Items → List Nat
  | .nil => []
  | .cons x xs => mentions x ++ mentioned xs
def mentionedIn : Fields → List Nat
  | .nil => []
  | .cons _ x fs => mentions x ++ mentionedIn fs
end

/-- The results of a family that are defined. Arguments that the family cannot read
give no results. If they mention no name, the question itself is refused. -/
def results (read : Items → Option Reading.Values) (xs : Items) : Option (Env → Option (List Value)) :=
  let defined (vs : Reading.Values) := vs.filterMap fun q => q.map Value.number
  match mentioned xs with
  | [] => (read xs).map fun vs _ => some (defined vs)
  | _ => some fun r => ((fills r xs).bind read).map defined

/-- The only value in a list, which can stand there more than once. -/
def only : List Value → Option Value
  | [] => none
  | v :: vs => if vs.all fun w => decide (w = v) then some v else none

/-! ### Questions about other unknowns -/

open Classical in
/-- The only value with a property. -/
noncomputable def the (p : Value → Prop) : Option Value :=
  if h : ∃ v, p v ∧ ∀ w, p w → w = v then some h.choose else none

/-- `q` is the value of `e` at a solution. -/
def Attained (s : Env → Prop) (e : Fun) (q : Rat) : Prop :=
  ∃ x, s x ∧ (e x).bind Value.rational = some q

/-- Combine numbers with a first one. The result is undefined if one of them is. -/
def total (op : Rat → Rat → Rat) : Rat → List (Option Rat) → Option Rat
  | t, [] => some t
  | t, q :: qs => q.bind fun q => total op (op t q) qs

/-- All solutions, each of them once. There have to be finitely many. -/
def Complete (s : Env → Prop) (xs : List Env) : Prop := xs.Nodup ∧ ∀ x, x ∈ xs ↔ s x

/-- The numbers `e` at all solutions, combined. -/
def Combined (op : Rat → Rat → Rat) (start : Rat) (s : Env → Prop) (e : Fun) (v : Value) : Prop :=
  ∃ xs, Complete s xs ∧
    (total op start (xs.map fun x => (e x).bind Value.rational)).map .number = some v

open Classical in
/-- Questions about the solutions `s` alone. -/
noncomputable def counting : List (Nat × ((Env → Prop) → Option Value)) := [
  (w!"count", fun s => the fun v => ∃ xs, Complete s xs ∧ v = .int xs.length),
  (w!"exists", fun s => some (.bit (decide (∃ x, s x))))]

open Classical in
/-- Questions about an expression `e` at the solutions `s`. -/
noncomputable def observing : List (Nat × ((Env → Prop) → Fun → Option Value)) := [
  (w!"sum", fun s e => the (Combined (· + ·) 0 s e)),
  (w!"product", fun s e => the (Combined (· * ·) 1 s e)),
  (w!"min", fun s e => the fun v => ∃ q, v = .number q ∧ Attained s e q ∧ ∀ t, Attained s e t → q ≤ t),
  (w!"max", fun s e => the fun v => ∃ q, v = .number q ∧ Attained s e q ∧ ∀ t, Attained s e t → t ≤ q),
  (w!"unique", fun s e => the fun v => ∃ x, s x ∧ (∀ y, s y → y = x) ∧ e x = some v),
  (w!"prove", fun s e => some (.bit (decide (∀ x, s x → e x = some (.bit true)))))]

/-- The rows for which the rule is true. The rule sees the row and the names around it. -/
def solutions (row : Env → Env → Prop) (rule : Fun) (r x : Env) : Prop :=
  row (x ++ r) x ∧ rule (x ++ r) = some (.bit true)

/-- The answer to a question inside an expression: a rule, or a rule and an expression. -/
noncomputable def ask (w : Nat) (row : Env → Env → Prop) : List Fun → Option Fun
  | [rule] => (counting.lookup w).map fun f r => f (solutions row rule r)
  | [rule, e] => (observing.lookup w).map fun f r => f (solutions row rule r) fun x => e (x ++ r)
  | _ => none

/-- The integers from one number up to another. -/
def Between (a b : Option Value) (v : Value) : Prop :=
  ∃ (i : Int) (l h : Rat), v = .int i ∧ a.bind Value.rational = some l ∧
    b.bind Value.rational = some h ∧ l ≤ i ∧ i ≤ h

/-- The value of a name. -/
def unknown : Items → Option Fun
  | .cons (.word n) .nil => some fun r => r.lookup n
  | _ => none

/-! ### Expressions and domains -/

variable (library : List Family)

/-- The family with a name. -/
def family (w : Nat) : Option Family := library.find? fun f => f.word == w

/-- The family in `{"from": [family, …]}` and its arguments. -/
def source : Items → Option (Family × Items)
  | .cons (.word w) xs => (family library w).map fun f => (f, xs)
  | _ => none

mutual
/-- What an expression stands for. -/
noncomputable def term : Data → Option Fun
  | .int i => some fun _ => some (.int i)
  | .bool b => some fun _ => some (.bit b)
  | .word w => some fun _ => some (.word w)
  | .object _ => none
  | .list .nil => none
  | .list (.cons (.word w) xs) => if w = w!"var" then unknown xs else operation w xs
  | .list (.cons _ _) => none

/-- A question about other unknowns, a table, an operator or a family. -/
noncomputable def operation (w : Nat) : Items → Option Fun
  | .nil => none
  | .cons (.object ds) xs => (frame ds).bind fun row => (terms xs).bind fun fs => ask w row fs
  | .cons x xs =>
    if w = w!"table" then
      match x, xs with
      | .list es, .cons (.list rs) .nil => (terms es).bind fun fs => (rows rs).map fun rs => table fs rs
      | _, _ => none
    else
      match operators.lookup w with
      | some op => (term x).bind fun f => (terms xs).bind fun fs => op (f :: fs)
      | none => (family library w).bind fun f =>
        (results f.read (.cons x xs)).map fun vs r => (vs r).bind only

noncomputable def terms : Items → Option (List Fun)
  | .nil => some []
  | .cons x xs => (term x).bind fun f => (terms xs).map fun fs => f :: fs

/-- The values that an unknown can have. -/
noncomputable def domain : Data → Option (Env → Value → Prop)
  | .word w =>
    if w = w!"integer" then some fun _ v => ∃ i : Int, v = .int i
    else if w = w!"rational" then some fun _ v => ∃ q : Rat, v = .number q
    else none
  | .list xs => (terms xs).map fun fs r v => ∃ f ∈ fs, f r = some v
  | .object (.cons n (.list xs) .nil) =>
    if n = w!"range" then
      (terms xs).bind fun
      | [a, b] => some fun r v => Between (a r) (b r) v
      | _ => none
    else if n = w!"from" then
      (source library xs).bind fun (f, ys) =>
        (results f.read ys).map fun vs r v => ∃ us, vs r = some us ∧ v ∈ us
    else none
  | _ => none

/-- Every unknown has a value in its domain. The domains see all names in `r`. -/
noncomputable def frame : Fields → Option (Env → Env → Prop)
  | .nil => some fun _ x => x = []
  | .cons n d ds => (domain d).bind fun d => (frame ds).map fun row r x =>
    ∃ v y, x = (n, v) :: y ∧ d r v ∧ row r y
end

/-! ### Whole questions -/

def Fields.names : Fields → List Nat
  | .nil => []
  | .cons n _ fs => n :: names fs

mutual
/-- Every name is declared, and an inner question declares only new names. -/
def closed (ns : List Nat) : Data → Bool
  | .list (.cons (.word _) (.cons (.object ds) xs)) =>
    let ms := Fields.names ds
    Reading.distinct ms && ms.all (fun m => !ns.contains m) && closedIn (ms ++ ns) ds &&
      closedItems (ms ++ ns) xs
  | .list xs =>
    match name xs with
    | some n => ns.contains n
    | none => closedItems ns xs
  | .object fs => closedIn ns fs
  | _ => true
def closedItems (ns : List Nat) : Items → Bool
  | .nil => true
  | .cons x xs => closed ns x && closedItems ns xs
def closedIn (ns : List Nat) : Fields → Bool
  | .nil => true
  | .cons _ x fs => closed ns x && closedIn ns fs
end

/-- The numbers in `["tuple", a, b]`, or the only one. Costs are compared from their first
number on. -/
noncomputable def cost (d : Data) : Option (Env → Option (List Rat)) :=
  let numbers (fs : List Fun) (r : Env) := (values fs r).bind fun vs => vs.mapM Value.rational
  match d with
  | e!["tuple" | xs] => (terms library xs).map numbers
  | d => (term library d).map fun f => numbers [f]

/-- What answers a request about the rows `X`. -/
def Replies (X : Type) : Request → Type
  | .all => X → Prop
  | .count => Option Nat
  | .classify => Ask.Shape
  | .prove _ => Unit
  | _ => X

/-- What answers a request. -/
abbrev Reply : Request → Type := Replies Env

/-- A request about the rows in `scope` for which the rule is true. A solution without a
defined cost takes no part in a minimum or a maximum. -/
noncomputable def request (scope rule : Env → Prop) : (a : Request) → Option (Meaning Env (Reply a))
  | .one => some ⟨some scope, rule, .one⟩
  | .unique => some ⟨some scope, rule, .unique⟩
  | .all => some ⟨some scope, rule, .all⟩
  | .count => some ⟨some scope, rule, .count⟩
  | .classify => some ⟨some scope, rule, .classifySize⟩
  | .min c => (cost library c).map fun f =>
    ⟨some scope, fun x => rule x ∧ (f x).isSome, .min fun x => (f x).getD []⟩
  | .max c => (cost library c).map fun f =>
    ⟨some scope, fun x => rule x ∧ (f x).isSome, .max fun x => (f x).getD []⟩
  | .prove c => (term library c).map fun f =>
    ⟨some scope, rule, .prove fun x => f x = some (.bit true)⟩

/-- The part of a request that is an expression. -/
def subject : Request → Data
  | .min c | .max c | .prove c => c
  | _ => .bool true

/-- The names of a question differ, and it uses no other names. -/
def declared (ds : Fields) (rule : Data) (a : Request) : Bool :=
  let ns := Fields.names ds
  Reading.distinct ns && closedIn ns ds && closed ns rule && closed ns (subject a)

/-- What a question means. -/
noncomputable def meaning (q : Statement) : Option (Meaning Env (Reply q.request)) :=
  match q.scope with
  | .named ds =>
    if declared ds q.rule q.request then
      (frame library ds).bind fun row => (term library q.rule).bind fun rule =>
        request library (fun x => row x x) (fun x => rule x = some (.bit true)) q.request
    else none
  | _ => none

end Problema.General
