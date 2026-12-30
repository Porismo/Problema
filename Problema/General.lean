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

/-- A number, a truth value or a label, as a part of a tuple. -/
inductive Atom where
  | int (i : Int)
  | ratio (q : Rat)
  | bit (b : Bool)
  | word (w : Nat)
  deriving DecidableEq

/-- The parts of a tuple. -/
abbrev Tuple := List Atom

/-- An exact number, a truth value, a label or a finite set. `ratio` is only for numbers that are
not integers, so that every number has one form. The members of a set are tuples. A single value
stands there as a tuple of one. `tuple` is only a member of a set that is written out. -/
inductive Value where
  | int (i : Int)
  | ratio (q : Rat)
  | bit (b : Bool)
  | word (w : Nat)
  | tuple (parts : Tuple)
  | set (members : List Tuple)
  deriving DecidableEq

namespace Value

def number (q : Rat) : Value := if q.den = 1 then .int q.num else .ratio q

def rational : Value → Option Rat
  | .int i => some i
  | .ratio q => some q
  | _ => none

/-- A single value as a part of a tuple. -/
def atom : Value → Option Atom
  | .int i => some (.int i)
  | .ratio q => some (.ratio q)
  | .bit b => some (.bit b)
  | .word w => some (.word w)
  | _ => none

/-- A value as a member of a set. -/
def member : Value → Option Tuple
  | .tuple ps => some ps
  | v => v.atom.map fun a => [a]

end Value

/-- A part of a tuple as a value. -/
def Atom.value : Atom → Value
  | .int i => .int i
  | .ratio q => .ratio q
  | .bit b => .bit b
  | .word w => .word w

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

/-- A family of mathematical questions. `read` gives the results by definition. A result can
be undefined. -/
structure Family where
  word : Nat
  read : Items → Option Reading.Values

/-- A single value as it is written in a question. -/
def Value.data : Value → Option Data
  | .int i => some (.int i)
  | .ratio q => some e!["div", .int q.num, .int q.den]
  | .bit b => some (.bool b)
  | .word w => some (.word w)
  | _ => none

/-- The name in `["var", name]`. -/
def name : Items → Option Nat
  | i![.word w!"var", .word n] => some n
  | _ => none

mutual
/-- Write the values of the names into the arguments of a family. -/
def fill (r : Env) : Data → Option Data
  | .list xs =>
    match name xs with
    | some n => (r.lookup n).bind Value.data
    | none => (fills r xs).map .list
  | d => some d
def fills (r : Env) : Items → Option Items
  | .nil => some .nil
  | .cons x xs => (fill r x).bind fun x => (fills r xs).map fun xs => .cons x xs
end

/-- The question in `["answer", {…}]`. -/
def asked : Items → Option Fields
  | .cons (.word w) (.cons (.object fs) .nil) => if w = w!"answer" then some fs else none
  | _ => none

/-- The name `n` that `"$n"` stands for in such a question. -/
def pointer (w : Nat) : Option Nat := if w % 256 = 36 then some (w / 256) else none

mutual
/-- The names around a question that it uses as `"$n"`. -/
def pointers : Data → List Nat
  | .word w => (pointer w).toList
  | .list xs => pointersOf xs
  | .object fs => pointersIn fs
  | _ => []
def pointersOf : Items → List Nat
  | .nil => []
  | .cons x xs => pointers x ++ pointersOf xs
def pointersIn : Fields → List Nat
  | .nil => []
  | .cons _ x fs => pointers x ++ pointersIn fs
end

mutual
/-- Write the integers with these names into a question. -/
def point (r : Env) : Data → Option Data
  | .word w =>
    match pointer w with
    | some n => match r.lookup n with
      | some (.int i) => some (.int i)
      | _ => none
    | none => some (.word w)
  | .list xs => (pointOf r xs).map .list
  | .object fs => (pointIn r fs).map .object
  | d => some d
def pointOf (r : Env) : Items → Option Items
  | .nil => some .nil
  | .cons x xs => (point r x).bind fun x => (pointOf r xs).map fun xs => .cons x xs
def pointIn (r : Env) : Fields → Option Fields
  | .nil => some .nil
  | .cons n x fs => (point r x).bind fun x => (pointIn r fs).map fun fs => .cons n x fs
end

mutual
/-- The names that an expression mentions, including those of its inner questions. -/
def mentions : Data → List Nat
  | .list xs =>
    match name xs with
    | some n => [n]
    | none => match asked xs with
      | some fs => pointersIn fs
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
def results (read : Items → Option Reading.Values) (xs : Items) : Option
    (Env → Option (List Value)) :=
  let defined (vs : Reading.Values) := vs.filterMap fun q => q.map Value.number
  match mentioned xs with
  | [] => (read xs).map fun vs _ => some (defined vs)
  | _ => some fun r => ((fills r xs).bind read).map defined

/-- The only value in a list, which can stand there more than once. -/
def only : List Value → Option Value
  | [] => none
  | v :: vs => if vs.all fun w => decide (w = v) then some v else none

open Classical in
/-- The only value with a property. -/
noncomputable def the (p : Value → Prop) : Option Value :=
  if h : ∃ v, p v ∧ ∀ w, p w → w = v then some h.choose else none

/-! ### Sets -/

/-- The place of a value among others, as numbers that are compared from the first one on. Numbers
come first, by size, then `false` and `true`, then labels letter by letter. (The last number of an
integer and a fraction differs, so that no two values have the same place.) -/
def Atom.place : Atom → List Rat
  | .int i => [0, i, 0]
  | .ratio q => [0, q, 1]
  | .bit b => [1, if b then 1 else 0]
  | .word w => 2 :: (Word.bytes w).map Nat.cast

/-- The tuples stand in increasing order, each of them once. They are compared from their first
part on. -/
def Ordered (ms : List Tuple) : Prop :=
  ms.Pairwise fun a b => a.map Atom.place < b.map Atom.place

/-- `v` is the set of all tuples with the property `p`. No other list has the same members in this
order. So a set is one value. -/
def Collects (p : Tuple → Prop) (v : Value) : Prop :=
  ∃ ms, v = .set ms ∧ Ordered ms ∧ ∀ m, m ∈ ms ↔ p m

/-- Operators on sets. Each of them says when `v` is its value, for the values `vs` of its parts. -/
def relations : List (Nat × (List Value → Value → Prop)) := [
  (w!"tuple", fun vs v => ∃ m, vs = m.map Atom.value ∧ v = .tuple m),
  (w!"set", fun vs v => ∃ ms : List Tuple, vs.map Value.member = ms.map some ∧
    Collects (· ∈ ms) v),
  (w!"in", fun vs v => ∃ m s, vs = m.map Atom.value ++ [.set s] ∧ v = .bit (decide (m ∈ s))),
  (w!"size", fun vs v => ∃ s, vs = [.set s] ∧ v = .int s.length),
  (w!"subset", fun vs v => ∃ s t, vs = [.set s, .set t] ∧ v = .bit (decide (∀ m ∈ s, m ∈ t))),
  (w!"union", fun vs v => ∃ ss, vs = List.map .set ss ∧ Collects (fun m => ∃ s ∈ ss, m ∈ s) v),
  (w!"intersection", fun vs v => ∃ s ss, vs = .set s :: List.map .set ss ∧
    Collects (fun m => m ∈ s ∧ ∀ t ∈ ss, m ∈ t) v),
  (w!"difference", fun vs v => ∃ s t, vs = [.set s, .set t] ∧ Collects (fun m => m ∈ s ∧ m ∉ t) v)]

/-! ### Answers

A question of the dictionary is a value too, if its answer is one number, a truth value or a
label. -/

/-- The class of a set of solutions, as an answer says it. -/
def label : Ask.Shape → Nat
  | .empty => w!"empty"
  | .singleton => w!"singleton"
  | .boundedMany => w!"boundedMany"
  | .unbounded => w!"unbounded"

/-- The cost `c` is an integer or a rational number in the usual order, and `v` is its value. -/
inductive Number : (C : Type) → LE C → C → Value → Prop
  | int (i : Int) : Number Int inferInstance i (.int i)
  | rational (q : Rat) : Number Rat inferInstance q (.number q)

/-- `v` answers a question about the rows `p`: the number of solutions if it is finite, the
truth of the claim, the class of the solutions, or the least or the greatest cost. -/
def Answers {X A : Type} (p : X → Prop) : Question X A → Value → Prop
  | .count, v => ∃ n : Nat, (Ask.count p).valid (some n) ∧ v = .int n
  | .prove claim, v => ∃ b : Bool, (b = true ↔ ∀ x, p x → claim x) ∧ v = .bit b
  | .classify, v => ∃ s, (Domain.classify p).valid s ∧ v = .word (label s)
  | .classifySize, v => ∃ s, (classifySize p).valid s ∧ v = .word (label s)
  | .classifyInt, v => ∃ s, (Ask.classify p).valid s ∧ v = .word (label s)
  | @Question.min _ C i f, v => ∃ x, (Ask.optimize p f).valid x ∧ Number C i (f x) v
  | @Question.max _ C i _ f, v => ∃ x, (Ask.greatest p f).valid x ∧ Number C i (f x) v
  | .one, _ | .unique, _ | .all, _ => False

/-- The answer to a question of the dictionary. -/
noncomputable def worth (q : Statement) : Option Value :=
  the fun v => ∃ r, @Problema.meaning ⟨[]⟩ q = some r ∧
    Answers r.meaning.feasible r.meaning.question v

/-- The value of `["answer", {…}]`. -/
noncomputable def reply (fs : Fields) : Fun := fun r =>
  ((pointIn r fs).bind fun fs => Statement.ofJson (.object fs)).bind worth

/-! ### Questions about other unknowns -/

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

/-- The values of some expressions as a tuple. -/
def tuple (es : List Fun) (r : Env) : Option Tuple :=
  (values es r).bind fun vs => vs.mapM Value.atom

/-- `v` is the set of the tuples `e` at the solutions `s`. All of them have to be defined. -/
def Gathered (s : Env → Prop) (e : Env → Option Tuple) (v : Value) : Prop :=
  (∀ x, s x → e x ≠ none) ∧ Collects (fun m => ∃ x, s x ∧ e x = some m) v

/-- The answer to a question inside an expression: a rule, or a rule and an expression. A set has
one or more expressions, which form its members. -/
noncomputable def ask (w : Nat) (row : Env → Env → Prop) : List Fun → Option Fun
  | [rule] => (counting.lookup w).map fun f r => f (solutions row rule r)
  | rule :: e :: es =>
    if w = w!"set" then
      some fun r => the (Gathered (solutions row rule r) fun x => tuple (e :: es) (x ++ r))
    else if es.isEmpty then
      (observing.lookup w).map fun f r => f (solutions row rule r) fun x => e (x ++ r)
    else none
  | [] => none

/-- The integers from one number up to another. -/
def Between (a b : Option Value) (v : Value) : Prop :=
  ∃ (i : Int) (l h : Rat), v = .int i ∧ a.bind Value.rational = some l ∧
    b.bind Value.rational = some h ∧ l ≤ i ∧ i ≤ h

/-- The tuple has one value from each of the domains. -/
def Across : List (Env → Value → Prop) → Env → Tuple → Prop
  | [], _, [] => True
  | D :: Ds, r, a :: m => D r a.value ∧ Across Ds r m
  | _, _, _ => False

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
  | .nil => if w = w!"set" then some fun _ => some (.set []) else none
  | .cons (.object ds) xs =>
    if w = w!"answer" then match xs with
      | .nil => some (reply ds)
      | _ => none
    else (frame ds).bind fun row => (terms xs).bind fun fs => ask w row fs
  | .cons x xs =>
    if w = w!"table" then
      match x, xs with
      | .list es, .cons (.list rs) .nil => (terms es).bind fun fs => (rows rs).map fun rs =>
          table fs rs
      | _, _ => none
    else
      match operators.lookup w, relations.lookup w with
      | some op, _ => (term x).bind fun f => (terms xs).bind fun fs => op (f :: fs)
      | none, some p => (term x).bind fun f => (terms xs).map fun fs r =>
        (values (f :: fs) r).bind fun vs => the (p vs)
      | none, none => (family library w).bind fun f =>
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
    else if n = w!"subset" then
      (axes xs).map fun Ds r v => ∃ ms, v = .set ms ∧ Ordered ms ∧ ∀ m ∈ ms, Across Ds r m
    else if n = w!"in" then
      (term (.list xs)).map fun f r v => ∃ ms a, f r = some (.set ms) ∧ [a] ∈ ms ∧ v = a.value
    else none
  | _ => none

/-- Several domains. -/
noncomputable def axes : Items → Option (List (Env → Value → Prop))
  | .nil => some []
  | .cons d ds => (domain d).bind fun D => (axes ds).map fun Ds => D :: Ds

/-- Every unknown has a value in its domain. The domains see all names in `r`. -/
noncomputable def frame : Fields → Option (Env → Env → Prop)
  | .nil => some fun _ x => x = []
  | .cons n d ds => (domain d).bind fun d => (frame ds).map fun row r x =>
    ∃ v y, x = (n, v) :: y ∧ d r v ∧ row r y
end

/-! ### Well-formed questions

A question means something only if each name is new, if the values of the names do not depend
on each other in a circle, if every part is of the right kind and if every family can read its
arguments. This excludes questions that would mean something else than they seem to say, such
as a condition that is a number. -/

/-- Letters from a to z, digits and `_`, up to 32 of them and no digit at first. -/
def spelled (w : Nat) : Bool :=
  let letter (c : Nat) := (Nat.ble 97 c && Nat.ble c 122) ||
    (Nat.ble 65 c && Nat.ble c 90) || Nat.beq c 95
  let digit (c : Nat) := Nat.ble 48 c && Nat.ble c 57
  match Word.bytes w with
  | [] => false
  | c :: cs => letter c && cs.all (fun c => letter c || digit c) && Nat.ble cs.length 31

/-- Up to 32 letters and signs that everyone can tell apart. `$` at first is for parameters. -/
def printable (w : Nat) : Bool :=
  match Word.bytes w with
  | [] => false
  | c :: cs => !Nat.beq c 36 && (c :: cs).all (fun c => Nat.ble 32 c && Nat.ble c 126) &&
    Nat.ble cs.length 31

/-- What a part of a tuple is. `nothing` fits everywhere. -/
inductive Column where
  | number | truth | label | nothing
  deriving DecidableEq

def Column.join : Column → Column → Option Column
  | .nothing, k | k, .nothing => some k
  | j, k => if j = k then some j else none

/-- The common columns of two sets, which have equally many. -/
def Column.joins : List Column → List Column → Option (List Column)
  | [], [] => some []
  | j :: js, k :: ks => (j.join k).bind fun k => (joins js ks).map fun ks => k :: ks
  | _, _ => none

/-- What an expression calculates. `nothing` fits everywhere. It is the kind of a name that has
no values. A set has the kinds of its columns. The set without members is written without any, and
fits every set. -/
inductive Kind where
  | number | truth | label | nothing
  | tuple (parts : List Column)
  | set (columns : Option (List Column))
  deriving DecidableEq

/-- What two expressions have in common. A tuple only stands in a set, where `Kind.member` takes
it. -/
def Kind.join : Kind → Kind → Option Kind
  | .tuple _, _ | _, .tuple _ => none
  | .nothing, k | k, .nothing => some k
  | .set none, .set k | .set k, .set none => some (.set k)
  | .set (some j), .set (some k) => (Column.joins j k).map fun k => .set (some k)
  | j, k => if j = k then some j else none

/-- A single value as a part of a tuple. -/
def Kind.column : Kind → Option Column
  | .number => some .number
  | .truth => some .truth
  | .label => some .label
  | .nothing => some .nothing
  | _ => none

/-- A part of a tuple as a single value. -/
def Column.kind : Column → Kind
  | .number => .number
  | .truth => .truth
  | .label => .label
  | .nothing => .nothing

/-- The kind of a set with a member of the kind `k`. -/
def Kind.member : Kind → Option Kind
  | .tuple cs => some (.set (some cs))
  | k => k.column.map fun c => .set (some [c])

/-- The common kind of several expressions and of the place where they stand. -/
def Kind.all : Kind → List Kind → Option Kind
  | k, [] => some k
  | k, j :: js => (k.join j).bind fun k => all k js

def Kind.is (k : Kind) (found : Option Kind) : Bool := (found.bind k.join).isSome

def Value.kind : Value → Option Kind
  | .int _ | .ratio _ => some .number
  | .bit _ => some .truth
  | .word w => if printable w then some .label else none
  | _ => none

/-- The kind of the parts of an operator, and of its value. -/
def signatures : List (Nat × Kind × Kind) := [
  (w!"add", .number, .number), (w!"mul", .number, .number), (w!"sub", .number, .number),
  (w!"div", .number, .number), (w!"mod", .number, .number), (w!"pow", .number, .number),
  (w!"min", .number, .number), (w!"max", .number, .number), (w!"neg", .number, .number),
  (w!"abs", .number, .number), (w!"floor", .number, .number), (w!"le", .number, .truth),
  (w!"lt", .number, .truth), (w!"ge", .number, .truth), (w!"gt", .number, .truth),
  (w!"eq", .nothing, .truth), (w!"ne", .nothing, .truth), (w!"distinct", .nothing, .truth),
  (w!"not", .truth, .truth), (w!"and", .truth, .truth), (w!"or", .truth, .truth),
  (w!"implies", .truth, .truth)]

/-- The kind of an operator's value, from the kinds of its parts. -/
def produced (w : Nat) : List Kind → Option Kind
  | c :: ks =>
    if w = w!"if" then (Kind.join .truth c).bind fun _ => Kind.all .nothing ks
    else if w = w!"when" then (Kind.join .truth c).bind fun _ => Kind.all .nothing ks
    else (signatures.lookup w).bind fun (part, value) => (part.all (c :: ks)).map fun _ => value
  | [] => none

/-- The kind of the value of an operator on sets, from the kinds of its parts. -/
def related (w : Nat) (ks : List Kind) : Option Kind :=
  if w = w!"tuple" then if ks.length < 2 then none else (ks.mapM Kind.column).map .tuple
  else if w = w!"set" then (ks.mapM Kind.member).bind (Kind.all (.set none))
  else if w = w!"in" then
    match ks.getLast?, ks.dropLast.mapM Kind.column with
    | some s, some (c :: cs) => (Kind.join (.set (some (c :: cs))) s).map fun _ => .truth
    | _, _ => none
  else if w = w!"size" then
    if ks.length = 1 then (Kind.all (.set none) ks).map fun _ => .number else none
  else if w = w!"subset" then
    if ks.length = 2 then (Kind.all (.set none) ks).map fun _ => .truth else none
  else if w = w!"difference" then if ks.length = 2 then Kind.all (.set none) ks else none
  else if ks.length < 2 then none else Kind.all (.set none) ks

/-- The kind of the answer to an inner question, from the kinds of its rule and its expressions. -/
def answered (w : Nat) : List Kind → Option Kind
  | [rule] => (Kind.join .truth rule).bind fun _ =>
    if w = w!"count" then some .number else if w = w!"exists" then some .truth else none
  | rule :: e :: es => (Kind.join .truth rule).bind fun _ =>
    if w = w!"set" then ((e :: es).mapM Kind.column).map fun cs => .set (some cs)
    else if w = w!"unique" then Kind.join .nothing e
    else if w = w!"prove" then Kind.join .truth e
    else Kind.join .number e
  | [] => none

/-- The kind of the answer to a question of the dictionary. -/
def replied (fs : Fields) : Option Kind :=
  match fs.get w!"ask" with
  | some (.word w) =>
    if w = w!"count" || w = w!"min" || w = w!"max" then some .number
    else if w = w!"prove" || w = w!"prove-le" then some .truth
    else if w = w!"classify" then some .label
    else none
  | _ => none

/-- Every value in a row of a table has the kind of its column. -/
def fitting : List Kind → List Value → Bool
  | [], [] => true
  | k :: ks, v :: vs => k.is v.kind && fitting ks vs
  | _, _ => false

/-- The names around an expression: all of them, and those with a value and its kind. -/
structure Scope where
  names : List Nat
  known : List (Nat × Kind)

/-- A name, what its values mention and which kind they have. -/
structure Entry where
  name : Nat
  needs : List Nat
  kind : Scope → Option Kind

/-- The names do not stand for something else already. -/
def Scope.new (s : Scope) (ns : List Nat) : Bool :=
  Reading.distinct ns && ns.all fun n => spelled n && !s.names.contains n

/-- Take the names one by one, each as soon as its values depend on no name that still waits.
The number bounds the steps. -/
def Scope.enter (s : Scope) : Nat → List Entry → Option Scope
  | _, [] => some s
  | 0, _ => none
  | n + 1, es =>
    (es.find? fun e => es.all fun f => !e.needs.contains f.name).bind fun e =>
      (e.kind s).bind fun k =>
        enter { s with known := (e.name, k) :: s.known } n
          (es.filter fun f => !Nat.beq f.name e.name)

/-- The names of a question or of an inner question. -/
def Scope.open (s : Scope) (es : List Entry) : Option Scope :=
  let ns := es.map Entry.name
  if s.new ns then enter { s with names := ns ++ s.names } es.length es else none

/-- An inner question needs a name. Without one it would only repeat its rule. -/
def Scope.inner (s : Scope) (es : List Entry) : Option Scope :=
  if es.isEmpty then none else s.open es

mutual
/-- The kind of an expression, if it is well-formed. -/
def kind : Data → Scope → Option Kind
  | .int _, _ => some .number
  | .bool _, _ => some .truth
  | .word w, _ => (Value.word w).kind
  | .object _, _ => none
  | .list .nil, _ => none
  | .list (.cons (.word w) xs), s =>
    if w = w!"var" then
      match xs with
      | .cons (.word n) .nil => s.known.lookup n
      | _ => none
    else kindOf w xs s
  | .list (.cons _ _), _ => none
termination_by structural d => d

/-- The kind of an operation. The arguments of a family are for the family to read, and the names
in them are numbers. -/
def kindOf (w : Nat) : Items → Scope → Option Kind
  | .nil, _ => if w = w!"set" then some (.set none) else none
  | .cons (.object ds) xs, s =>
    if w = w!"answer" then match xs with
      | .nil => if (pointersIn ds).all fun n => Kind.number.is (s.known.lookup n) then replied ds
        else none
      | _ => none
    else (s.inner (entries ds)).bind fun s => (kinds xs s).bind (answered w)
  | .cons x xs, s =>
    if w = w!"table" then
      match x, xs with
      | .list es, .cons (.list rs) .nil => (kinds es s).bind fun ks => (rows rs).bind fun rs =>
        if rs.all (fitting ks) then some .truth else none
      | _, _ => none
    else if (operators.lookup w).isSome then
      (kind x s).bind fun k => (kinds xs s).bind fun ks => produced w (k :: ks)
    else if (relations.lookup w).isSome then
      (kind x s).bind fun k => (kinds xs s).bind fun ks => related w (k :: ks)
    else if (mentioned (.cons x xs)).all fun n => Kind.number.is
      (s.known.lookup n) then some .number
    else none

def kinds : Items → Scope → Option (List Kind)
  | .nil, _ => some []
  | .cons x xs, s => (kind x s).bind fun k => (kinds xs s).map fun ks => k :: ks

/-- The kind of the values in a domain. -/
def valued : Data → Scope → Option Kind
  | .word _, _ => some .number
  | .list xs, s => (kinds xs s).bind (Kind.all .nothing)
  | .object (.cons n (.list xs) .nil), s =>
    if n = w!"range" then (kinds xs s).bind (Kind.all .number)
    else if n = w!"subset" then (sides xs s).bind fun
      | [] => none
      | cs => some (.set (some cs))
    else if n = w!"in" then (kind (.list xs) s).bind fun
      | .set (some [c]) => some c.kind
      | .set none | .nothing => some .nothing
      | _ => none
    else if (mentioned xs).all fun n => Kind.number.is (s.known.lookup n) then some .number
    else none
  | _, _ => none

/-- The columns of the sets in `{"subset": …}`. Each axis has finitely many values, so it is not
`"integer"` or `"rational"`. -/
def sides : Items → Scope → Option (List Column)
  | .nil, _ => some []
  | .cons (.word _) _, _ => none
  | .cons d ds, s =>
    ((valued d s).bind Kind.column).bind fun c => (sides ds s).map fun cs => c :: cs

def entries : Fields → List Entry
  | .nil => []
  | .cons n d ds => ⟨n, mentions d, valued d⟩ :: entries ds
end

def Fields.names : Fields → List Nat
  | .nil => []
  | .cons n _ fs => n :: names fs

/-- The numbers that are compared one after another. -/
def costs : Data → Items
  | e!["tuple" | xs] => xs
  | d => .cons d .nil

/-- A cost is a number, or a tuple of two or more. A claim is a condition. -/
def suits (s : Scope) : Request → Bool
  | .min c | .max c =>
    match c with
    | .list (.cons (.word w!"tuple") xs) =>
      match xs with
      | .cons _ (.cons _ _) => ((kinds xs s).bind (Kind.all .number)).isSome
      | _ => false
    | c => Kind.number.is (kind c s)
  | .prove c => Kind.truth.is (kind c s)
  | _ => true

/-- The names have values of known kinds, and the rule and the request fit them. -/
def declared (ds : Fields) (rule : Data) (a : Request) : Bool :=
  match Scope.open ⟨[], []⟩ (entries ds) with
  | some s => Kind.truth.is (kind rule s) && suits s a
  | none => false

mutual
/-- The families in an expression with their arguments, and the questions of the dictionary, from
left to right. -/
def calls : Data → List Data
  | .list (.cons (.word w) (.cons (.object ds) xs)) =>
    if w = w!"answer" then [.list (.cons (.word w) (.cons (.object ds) xs))]
    else callsIn ds ++ callsOf xs
  | .list (.cons (.word f) xs) =>
    if f = w!"var" then []
    else if f = w!"table" then callsAt xs
    else if (operators.lookup f).isSome || (relations.lookup f).isSome then callsOf xs
    else [.list (.cons (.word f) xs)]
  | _ => []
def callsAt : Items → List Data
  | .cons (.list xs) _ => callsOf xs
  | _ => []
def callsOf : Items → List Data
  | .nil => []
  | .cons x xs => calls x ++ callsOf xs
def callsIn : Fields → List Data
  | .nil => []
  | .cons _ d ds => callsFor d ++ callsIn ds
/-- The same in a domain. -/
def callsFor : Data → List Data
  | .list xs => callsOf xs
  | .object (.cons n (.list xs) .nil) =>
    if n = w!"from" then [.list xs]
    else if n = w!"subset" then callsAcross xs
    else if n = w!"in" then calls (.list xs)
    else callsOf xs
  | _ => []
def callsAcross : Items → List Data
  | .nil => []
  | .cons d ds => callsFor d ++ callsAcross ds
end

/-- All families and questions of the dictionary in a question. -/
def used (ds : Fields) (rule : Data) (a : Request) : List Data :=
  callsIn ds ++ (calls rule ++ match a with
    | .min c | .max c => callsOf (costs c)
    | .prove c => calls c
    | _ => [])

/-- Every name has a number. -/
def numeric (r : Env) : Bool := r.all fun x => x.2.rational.isSome

/-- With some numbers for the names in them, a family can read its arguments and a question of the
dictionary has a meaning. `results` looks at arguments without names. -/
def Readable : Data → Prop
  | .list (.cons (.word w) xs) =>
    match asked (.cons (.word w) xs) with
    | some fs => ∃ r d q, numeric r = true ∧ pointIn r fs = some d ∧
      Statement.ofJson (.object d) = some q ∧ (@Problema.meaning ⟨[]⟩ q).isSome
    | none => mentioned xs = [] ∨ ∃ f r, family library w = some f ∧ numeric r = true ∧
      ((fills r xs).bind f.read).isSome
  | _ => False

/-! ### Whole questions -/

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

open Classical in
/-- What a question means. -/
noncomputable def meaning (q : Statement) : Option (Meaning Env (Reply q.request)) :=
  match q.scope with
  | .named ds =>
    if declared ds q.rule q.request ∧ ∀ c ∈ used ds q.rule q.request, Readable library c then
      (frame library ds).bind fun row => (term library q.rule).bind fun rule =>
        request library (fun x => row x x) (fun x => rule x = some (.bit true)) q.request
    else none
  | _ => none

end Problema.General
