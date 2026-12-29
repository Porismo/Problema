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

/-- A family of mathematical questions. `read` gives the results by definition. A result can
be undefined. -/
structure Family where
  word : Nat
  read : Items → Option Reading.Values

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
      | .list es, .cons (.list rs) .nil => (terms es).bind fun fs => (rows rs).map fun rs =>
          table fs rs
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

/-- What an expression calculates. `nothing` fits everywhere. It is the kind of a name that has
no values. -/
inductive Kind where
  | number | truth | label | nothing
  deriving DecidableEq

def Kind.join : Kind → Kind → Option Kind
  | .nothing, k | k, .nothing => some k
  | j, k => if j = k then some j else none

/-- The common kind of several expressions and of the place where they stand. -/
def Kind.all : Kind → List Kind → Option Kind
  | k, [] => some k
  | k, j :: js => (k.join j).bind fun k => all k js

def Kind.is (k : Kind) (found : Option Kind) : Bool := (found.bind k.join).isSome

def Value.kind : Value → Option Kind
  | .int _ | .ratio _ => some .number
  | .bit _ => some .truth
  | .word w => if printable w then some .label else none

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

/-- The kind of the answer to an inner question, from the kinds of its rule and its expression. -/
def answered (w : Nat) : List Kind → Option Kind
  | [rule] => (Kind.join .truth rule).bind fun _ =>
    if w = w!"count" then some .number else if w = w!"exists" then some .truth else none
  | [rule, e] => (Kind.join .truth rule).bind fun _ =>
    if w = w!"unique" then some e
    else if w = w!"prove" then Kind.join .truth e
    else Kind.join .number e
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
  | .nil, _ => none
  | .cons (.object ds) xs, s => (s.inner (entries ds)).bind fun s => (kinds xs s).bind (answered w)
  | .cons x xs, s =>
    if w = w!"table" then
      match x, xs with
      | .list es, .cons (.list rs) .nil => (kinds es s).bind fun ks => (rows rs).bind fun rs =>
        if rs.all (fitting ks) then some .truth else none
      | _, _ => none
    else if (operators.lookup w).isSome then
      (kind x s).bind fun k => (kinds xs s).bind fun ks => produced w (k :: ks)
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
    else if (mentioned xs).all fun n => Kind.number.is (s.known.lookup n) then some .number
    else none
  | _, _ => none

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
/-- The families in an expression with their arguments, from left to right. -/
def calls : Data → List Data
  | .list (.cons (.word _) (.cons (.object ds) xs)) => callsIn ds ++ callsOf xs
  | .list (.cons (.word f) xs) =>
    if f = w!"var" then []
    else if f = w!"table" then callsAt xs
    else if (operators.lookup f).isSome then callsOf xs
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
  | .cons _ (.list xs) ds => callsOf xs ++ callsIn ds
  | .cons _ (.object (.cons n (.list xs) .nil)) ds =>
    (if n = w!"from" then [.list xs] else callsOf xs) ++ callsIn ds
  | .cons _ _ ds => callsIn ds
end

/-- All families in a question. -/
def used (ds : Fields) (rule : Data) (a : Request) : List Data :=
  callsIn ds ++ (calls rule ++ match a with
    | .min c | .max c => callsOf (costs c)
    | .prove c => calls c
    | _ => [])

/-- Every name has a number. -/
def numeric (r : Env) : Bool := r.all fun x => x.2.rational.isSome

/-- With some numbers for the names in them, a family can read its arguments. `results` looks
at arguments without names. -/
def Readable : Data → Prop
  | .list (.cons (.word w) xs) =>
    mentioned xs = [] ∨ ∃ f r, family library w = some f ∧ numeric r = true ∧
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
