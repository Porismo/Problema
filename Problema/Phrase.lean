import Problema.General
/-!
The controlled English of a general question. It says what each family stands for, repeats
the questions of the dictionary in full, gives every name its values, states one requirement
and asks one question. `write` gives the text of a question and `read` the question of a text.
-/

namespace Problema.General.Phrase
open Wording (symbols symbol span letter small)

/-! ### Writing -/

/-- The first words of a question in brackets. -/
def beginnings : List (Nat × Nat) := [
  (w!"count", w!"the number of "), (w!"exists", w!"there is "), (w!"prove", w!"every "),
  (w!"sum", w!"the sum of "), (w!"product", w!"the product of "),
  (w!"min", w!"the least value of "), (w!"max", w!"the greatest value of "),
  (w!"unique", w!"the value of "), (w!"set", w!"the set of ")]

def beginning (w : Nat) : List Nat := Word.bytes ((beginnings.lookup w).getD 0)

/-- What stands between an expression and the names over which it is observed. -/
def across (w : Nat) : List Nat := if w = w!"unique" then t!" at the only " else t!" over "

def integers : List Nat := t!"the integers"
def rationals : List Nat := t!"the rational numbers"

/-- A condition with its text. It is left out if it always holds. -/
def given : Data → List Nat → List Nat
  | .bool true, _ => []
  | _, text => t!" with " ++ text

mutual
/-- The text of an expression. A question of the dictionary stands in it as JSON. -/
def expr : Data → List Nat
  | .word w => Json.quote w
  | .int i => Json.number i
  | .bool b => Json.truth b
  | .list (.cons (.word w) (.cons (.object ds) (.cons r .nil))) =>
    40 :: (beginning w ++ (names true ds ++ (given r (expr r) ++ [41])))
  | .list (.cons (.word w) (.cons (.object ds) (.cons r (.cons e .nil)))) =>
    if w = w!"prove" then
      40 :: (beginning w ++ (names true ds ++ (given r (expr r) ++ (t!" satisfies " ++ (expr e ++ [41])))))
    else 40 :: (beginning w ++ (expr e ++ (across w ++
      (names true ds ++ (given r (expr r) ++ [41])))))
  | .list (.cons (.word w) (.cons (.object ds) (.cons r (.cons e es)))) =>
    40 :: (beginning w ++ (t!"tuple(" ++ (expr e ++ (chain w!", " 41 false es ++ (across w ++
      (names true ds ++ (given r (expr r) ++ [41])))))))
  | .list (.cons (.word f) xs) =>
    if f = w!"var" then Wording.name xs
    else if f = w!"table" then table xs
    else match symbols.lookup f with
      | some s => 40 :: chain s 41 true xs
      | none => Word.bytes f ++ 40 :: chain w!", " 41 true xs
  | .object fs => Json.write true (.object fs)
  | .list _ => []
termination_by structural d => d
def table : Items → List Nat
  | .cons (.list xs) (.cons rows .nil) =>
    t!"allowed([" ++ (chain w!", " 93 true xs ++ (t!", " ++ (Json.write true rows ++ [41])))
  | _ => []
def chain (sep close : Nat) (first : Bool) : Items → List Nat
  | .nil => [close]
  | .cons x xs => (if first then [] else Word.bytes sep) ++ (expr x ++ chain sep close false xs)
/-- `$x in 1..3, $y in the integers` -/
def names (first : Bool) : Fields → List Nat
  | .nil => []
  | .cons n d ds =>
    (if first then [] else t!", ") ++ (36 :: (Word.bytes n ++ (t!" in " ++ (values d ++ names false ds))))
/-- The values of a name. -/
def values : Data → List Nat
  | .word w => if w = w!"integer" then integers else if w = w!"rational" then rationals else []
  | .list xs => 91 :: chain w!", " 93 true xs
  | .object (.cons n d .nil) =>
    if n = w!"from" then t!"the results of " ++ expr d
    else if n = w!"in" then t!"the members of " ++ expr d
    else if n = w!"subset" then t!"the subsets of " ++ sides true d
    else ends d
  | _ => []
def ends : Data → List Nat
  | .list (.cons a (.cons b .nil)) => expr a ++ (t!".." ++ expr b)
  | _ => []
/-- `1..3 x ["a", "b"]` -/
def sides (first : Bool) : Data → List Nat
  | .list xs => sidesOf first xs
  | _ => []
def sidesOf (first : Bool) : Items → List Nat
  | .nil => []
  | .cons d ds => (if first then [] else t!" x ") ++ (values d ++ sidesOf false ds)
end

mutual
/-- The operators in an expression. `least` stands for a question about a least or a greatest
value, `range` for the values `a..b` of a name, and `subsets` and `members` for all subsets of
something and the members of a set as its values. -/
def words : Data → List Nat
  | .list (.cons (.word w) (.cons (.object ds) xs)) =>
    if w = w!"answer" then [w] else
      (if w = w!"min" || w = w!"max" then [w!"least"] else if w = w!"set" then [w] else []) ++
        (wordsIn ds ++ wordsOf xs)
  | .list (.cons (.word f) xs) =>
    if f = w!"table" then wordsAt xs
    else if (operators.lookup f).isSome || (relations.lookup f).isSome then f :: wordsOf xs
    else []
  | _ => []
def wordsAt : Items → List Nat
  | .cons (.list xs) _ => wordsOf xs
  | _ => []
def wordsOf : Items → List Nat
  | .nil => []
  | .cons x xs => words x ++ wordsOf xs
def wordsIn : Fields → List Nat
  | .nil => []
  | .cons _ d ds => wordsFor d ++ wordsIn ds
/-- The same in the values of a name. -/
def wordsFor : Data → List Nat
  | .list xs => wordsOf xs
  | .object (.cons n (.list xs) .nil) =>
    if n = w!"range" then n :: wordsOf xs
    else if n = w!"subset" then w!"subsets" :: wordsAcross xs
    else if n = w!"in" then w!"members" :: words (.list xs)
    else []
  | _ => []
def wordsAcross : Items → List Nat
  | .nil => []
  | .cons d ds => wordsFor d ++ wordsAcross ds
end

/-- The operators in a question. -/
def spoken (ds : Fields) (rule : Data) (a : Request) : List Nat :=
  wordsIn ds ++ (words rule ++ match a with
    | .min c | .max c => wordsOf (costs c)
    | .prove c => words c
    | _ => [])

/-- What a reader has to know about an operator. -/
def notes : List (Nat × Nat) := [
  (w!"div", w!"A division by 0 has no value."),
  (w!"mod", w!"A remainder, mod, is at least 0. It needs integers and a divisor other than 0."),
  (w!"pow", w!"A power needs an integer as its exponent. 0 to the power 0 is 1, and 0 has no \
    negative powers."),
  (w!"when", w!"when(c, e) is e if c is true. Otherwise it has no value."),
  (w!"least", w!"A least or a greatest value leaves out what has no value."),
  (w!"set", w!"A set has each of its members once, in no particular order. It has no value if one \
    of its members has none."),
  (w!"in", w!"in(e, s) is true if e is a member of s. With more parts before s, their tuple is \
    the member."),
  (w!"size", w!"size(s) is the number of members of s."),
  (w!"subset", w!"subset(s, t) is true if every member of s is a member of t."),
  (w!"difference", w!"difference(s, t) has the members of s that are no members of t."),
  (w!"subsets", w!"The subsets of A are all sets with members from A, also the empty set. A x B \
    stands for the tuples with one part from A and one from B."),
  (w!"members", w!"A name that ranges over the members of a set without a value has no values."),
  (w!"range", w!"a..b stands for the integers from a to b. It is empty if a or b has no value."),
  (w!"answer", w!"answer(...) is the answer to a question: a number, a truth value or the class \
    \"empty\", \"singleton\", \"boundedMany\" or \"unbounded\" of its solutions. If the question \
    says Minimize or Maximize, the answer is the least or the greatest value itself, not the \
    solution that has it. In the question, \"$n\" in quotation marks stands for the integer that \
    $n takes outside the question. The answer has no value if infinitely many solutions are \
    counted, if there is no least or greatest value or if the question has no meaning.")]

/-- One line about each of these operators that is in a question. -/
def remarks (ws : List Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (w, note) :: ns =>
    (if ws.any (Nat.beq w) then Word.bytes note ++ [10] else []) ++ remarks ws ns

/-- The opening line of a family, said about its results. The number counts letters to skip. -/
def about (f : List Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | n + 1, _ :: cs => about f n cs
  | 0, c :: cs =>
    if c = 67 then
      match strip t!"hoose $x from " cs with
      | some _ => t!"The results of " ++ (f ++ (t!"(...) are " ++ about f 14 cs))
      | none => c :: about f 0 cs
    else if c = 36 then
      match strip t!"x" cs with
      | some _ => t!"the result" ++ about f 1 cs
      | none => c :: about f 0 cs
    else c :: about f 0 cs

/-- One line about each family, in the order of their first use. -/
def explain (seen : List Nat) : List Data → List Nat
  | [] => if seen.isEmpty then []
    else t!"As a value, a family is its only result. Without exactly one result it has no \
      value. If one of its arguments does not suit it, a family has no results at all.\n"
  | d :: ds =>
    match Wording.line d with
    | none => explain seen ds
    | some line =>
      if seen.any (Nat.beq line) then explain seen ds
      else about (Word.bytes (Wording.head d)) 0 (Word.bytes line) ++
        (10 :: explain (line :: seen) ds)

/-- Move each line of a text to the right. -/
def indent : List Nat → List Nat
  | [] => []
  | c :: cs => if c = 10 then 10 :: 32 :: 32 :: indent cs else c :: indent cs

/-- An end of a range. A text such as `"$n"` keeps its quotation marks, because `$n` alone
is a name of the question. -/
def mark : Data → Data
  | .word w => .word (Word.pack (Json.quote w))
  | d => d

/-- Mark the ends of every range. -/
def marks : Fields → Fields
  | .nil => .nil
  | .cons n (.object (.cons r (.list (.cons a (.cons b .nil))) .nil)) ds =>
    .cons n (.object (.cons r (.list (.cons (mark a) (.cons (mark b) .nil))) .nil)) (marks ds)
  | .cons n d ds => .cons n d (marks ds)

/-- A question of the dictionary in full. -/
def question (fs : Fields) : List Nat :=
  match Statement.ofJson (.object fs) with
  | some q =>
    let scope := match q.scope with
      | .named ds => .named (marks ds)
      | s => s
    t!"answer(" ++ (Json.write true (.object fs) ++ (t!") answers this question:\n  " ++
      (indent (Wording.write { q with scope }) ++ [10])))
  | none => []

/-- The questions of the dictionary, in the order of their first use. -/
def questions (seen : List Nat) : List Data → List Nat
  | [] => []
  | .list xs :: ds =>
    match asked xs with
    | some fs =>
      let text := question fs
      let key := Word.pack text
      if seen.any (Nat.beq key) then questions seen ds
      else text ++ questions (key :: seen) ds
    | none => questions seen ds
  | _ :: ds => questions seen ds

/-- `Let $n range over 1..3.` -/
def lets : Fields → List Nat
  | .nil => []
  | .cons n d ds => t!"Let $" ++ (Word.bytes n ++ (t!" range over " ++ (values d ++ (t!".\n" ++ lets ds))))

/-- What is compared first, second and so on. -/
def order (first : Bool) : Items → List Nat
  | .nil => []
  | .cons x xs => (if first then [] else t!", then ") ++ (expr x ++ order false xs)

def several : Items → Bool
  | .cons _ (.cons _ _) => true
  | _ => false

def optimum (verb : List Nat) (c : Data) : List Nat :=
  verb ++ (order true (costs c) ++ (if several (costs c) then
    t!" over the solutions where they are defined." else t!" over the solutions where it is defined."))

def request : Request → List Nat
  | .min c => optimum t!"Minimize " c
  | .max c => optimum t!"Maximize " c
  | .prove c => t!"Prove " ++ (expr c ++ t!" for every solution.")
  | r => Wording.request r

/-- What holds for every question. -/
def first : List Nat :=
  t!"Choose a value for each name. A name takes each value once and leaves out what has no \
    value. An expression has no value if a part that it needs has none. One part can decide \
    \"and\", \"or\" or \"implies\". Then the other parts need no value. A condition without a \
    value does not hold.\n"

/-- The text of a question. -/
def write (q : Statement) : List Nat :=
  match q.scope with
  | .named ds => first ++ (remarks (spoken ds q.rule q.request) notes ++
      (explain [] (used ds q.rule q.request) ++ (questions [] (used ds q.rule q.request) ++
        (lets ds ++ (t!"Require " ++ (expr q.rule ++ (t!".\n" ++ request q.request)))))))
  | _ => []

/-! ### Reading -/

def begin? (cs : List Nat) : Option (Nat × List Nat) :=
  beginnings.findSome? fun (w, s) => (strip (Word.bytes s) cs).map fun r => (w, r)

mutual
/-- Read an expression. The number bounds the depth. -/
def term : Nat → List Nat → Option (Data × List Nat)
  | 0, _ => none
  | _ + 1, [] => none
  | f + 1, c :: cs =>
    if c = 36 then
      some (.list (.cons (.word w!"var") (.cons (.word (Word.pack (span letter cs).1)) .nil)),
        (span letter cs).2)
    else if c = 40 then
      match begin? cs with
      | some (w, cs) => inner w f cs
      | none => do
        let (x, cs) ← term f cs
        let (op, s, cs) ← symbol cs
        let (xs, cs) ← arguments s 41 true f cs
        some (.list (.cons (.word op) (.cons x xs)), cs)
    else if c = 123 then Json.value true (f + 1) (c :: cs)
    else match span small (c :: cs) with
      | (w :: ws, 40 :: cs) =>
        if Word.pack (w :: ws) = w!"allowed" then do
          let cs ← strip [91] cs
          let (names, cs) ← arguments w!", " 93 true f cs
          let cs ← strip t!", " cs
          let (rows, cs) ← Json.value true f cs
          let cs ← strip [41] cs
          some (.list (.cons (.word w!"table") (.cons (.list names) (.cons rows .nil))), cs)
        else do
          let (xs, cs) ← arguments w!", " 41 true f cs
          some (.list (.cons (.word (Word.pack (w :: ws))) xs), cs)
      | _ => Json.atom (c :: cs)
/-- Read what follows the first words of a question in brackets. -/
def inner (w : Nat) : Nat → List Nat → Option (Data × List Nat)
  | 0, _ => none
  | f + 1, cs =>
    if w = w!"count" || w = w!"exists" then do
      let (ds, cs) ← binders true f cs
      let (r, cs) ← condition f cs
      let cs ← strip [41] cs
      some (.list (.cons (.word w) (.cons (.object ds) (.cons r .nil))), cs)
    else if w = w!"prove" then do
      let (ds, cs) ← binders true f cs
      let (r, cs) ← condition f cs
      let (e, cs) ← term f (← strip t!" satisfies " cs)
      let cs ← strip [41] cs
      some (.list (.cons (.word w) (.cons (.object ds) (.cons r (.cons e .nil)))), cs)
    else do
      let (e, cs) ← term f cs
      let (ds, cs) ← binders true f (← strip (across w) cs)
      let (r, cs) ← condition f cs
      let cs ← strip [41] cs
      some (.list (.cons (.word w) (.cons (.object ds) (.cons r (costs e)))), cs)
def condition : Nat → List Nat → Option (Data × List Nat)
  | 0, _ => none
  | f + 1, cs =>
    match strip t!" with " cs with
    | some r => term f r
    | none => some (.bool true, cs)
def arguments (sep close : Nat) (first : Bool) : Nat → List Nat → Option (Items × List Nat)
  | 0, _ => none
  | f + 1, cs =>
    match strip [close] cs with
    | some r => some (.nil, r)
    | none => do
      let cs ← strip (if first then [] else Word.bytes sep) cs
      let (x, cs) ← term f cs
      let (xs, cs) ← arguments sep close false f cs
      some (.cons x xs, cs)
def binders (first : Bool) : Nat → List Nat → Option (Fields × List Nat)
  | 0, _ => none
  | f + 1, cs =>
    match strip (if first then [36] else t!", $") cs with
    | none => if first then none else some (.nil, cs)
    | some cs => do
      let (d, r) ← range f (← strip t!" in " (span letter cs).2)
      let (ds, r) ← binders false f r
      some (.cons (Word.pack (span letter cs).1) d ds, r)
/-- Read the values of a name. -/
def range : Nat → List Nat → Option (Data × List Nat)
  | 0, _ => none
  | f + 1, cs =>
    match strip t!"the " cs with
    | some r =>
      match strip t!"integers" r with
      | some r => some (.word w!"integer", r)
      | none =>
      match strip t!"rational numbers" r with
      | some r => some (.word w!"rational", r)
      | none =>
      match strip t!"subsets of " r with
      | some r => (across? f r).map fun (xs, r) => (.object (.cons w!"subset" (.list xs) .nil), r)
      | none => do
        let (n, r) ← match strip t!"members of " r with
          | some r => some (w!"in", r)
          | none => (strip t!"results of " r).map fun r => (w!"from", r)
        let (d, r) ← term f r
        match d with
        | .list xs => some (.object (.cons n (.list xs) .nil), r)
        | _ => none
    | none =>
      match strip [91] cs with
      | some cs => (arguments w!", " 93 true f cs).map fun (xs, r) => (.list xs, r)
      | none => do
        let (a, cs) ← term f cs
        let (b, cs) ← term f (← strip t!".." cs)
        some (.object (.cons w!"range" (.list (.cons a (.cons b .nil))) .nil), cs)
/-- Read `1..3 x ["a", "b"]`. -/
def across? : Nat → List Nat → Option (Items × List Nat)
  | 0, _ => none
  | f + 1, cs => do
    let (d, cs) ← range f cs
    match strip t!" x " cs with
    | some cs => (across? f cs).map fun (ds, cs) => (.cons d ds, cs)
    | none => some (.cons d .nil, cs)
end

/-- Read the names and their values, up to and including `Require`. Lines before them only
explain operators and families. -/
def readLets : Nat → List Nat → Option (Fields × List Nat)
  | 0, _ => none
  | f + 1, cs =>
    match strip t!"Require " cs with
    | some r => some (.nil, r)
    | none =>
    match strip t!"Let $" cs with
    | none => readLets f (Wording.skip cs)
    | some cs => do
      let (d, r) ← range f (← strip t!" range over " (span letter cs).2)
      let (ds, r) ← readLets f (← strip t!".\n" r)
      some (.cons (Word.pack (span letter cs).1) d ds, r)

def readOrder : Nat → List Nat → Option (Items × List Nat)
  | 0, _ => none
  | f + 1, cs => do
    let (x, r) ← term f cs
    match strip t!", then " r with
    | some r => (readOrder f r).map fun (xs, r) => (.cons x xs, r)
    | none => some (.cons x .nil, r)

/-- One number, or several that are compared one after another. -/
def together : Items → Data
  | .cons x .nil => x
  | xs => .list (.cons (.word w!"tuple") xs)

def readRequest (f : Nat) (cs : List Nat) : Option Request :=
  if cs = t!"Find one solution." then some .one
  else if cs = t!"Find the unique solution." then some .unique
  else if cs = t!"Find every solution." then some .all
  else if cs = t!"Count the solutions." then some .count
  else if cs = t!"Classify the solution set." then some .classify
  else
    match strip t!"Minimize " cs with
    | some cs => (readOrder f cs).map fun (xs, _) => .min (together xs)
    | none =>
    match strip t!"Maximize " cs with
    | some cs => (readOrder f cs).map fun (xs, _) => .max (together xs)
    | none => do
      let (c, _) ← term f (← strip t!"Prove " cs)
      some (.prove c)

/-- The question that a text could state. -/
def parse (cs : List Nat) : Option Statement := do
  let (ds, r) ← readLets cs.length (← strip first cs)
  let (rule, r) ← term cs.length r
  let request ← readRequest cs.length (← strip t!".\n" r)
  some ⟨.named ds, rule, request⟩

/-- Read a text. It is refused unless it is, letter by letter, the text of the question
that was understood. -/
def read (s : String) : Option Statement :=
  match parse (codes s) with
  | some q => if write q = codes s then some q else none
  | none => none

end Problema.General.Phrase
