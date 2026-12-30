import Problema.Answers
import Problema.Members
/-!
The computation of values. `run` finds the value of an expression by calculation and by search. It
can leave something open: a question about names without limits, a family that cannot read its
arguments, or a question of the dictionary whose answer no certificate proves. `Problema.Values`
proves that all it finds is right.
-/

namespace Problema.General

open Bounds (natural integer)

/-! ### The values of expressions -/

/-- The first `n` integers from `l` on. The kernel writes down only as many of them as a search
looks at. -/
noncomputable def upward : Nat → Int → List Value
  | 0, _ => []
  | n + 1, l => integer l fun l => .int l :: upward n (l + 1)

/-- The integers from `l` to `h`. -/
noncomputable def ints (l h : Int) : List Value := upward (h - l + 1).toNat l

/-- The integers from one number up to another. -/
noncomputable def span (a b : Option Value) : List Value :=
  match a.bind Value.rational, b.bind Value.rational with
  | some l, some h => ints l.ceil h.floor
  | _, _ => []

/-- Whether a value is an integer from one number up to another. -/
def between (a b : Option Value) (v : Value) : Bool :=
  match v, a.bind Value.rational, b.bind Value.rational with
  | .int i, some l, some h => decide (l ≤ i) && decide ((i : Rat) ≤ h)
  | _, _, _ => false

/-! ### What a calculation finds -/

/-- What a calculation finds for given values of the names. `sure` has an answer in every row.
`open` can have none, and then it says nothing about the row: not that an expression has no value
there, and not that a domain is empty. -/
inductive Finding (α : Type) where
  | sure (f : Env → α)
  | open (f : Env → Option α)

namespace Finding
variable {α β : Type}

def «at» : Finding α → Env → Option α
  | .sure f, r => some (f r)
  | .open f, r => f r

def map (h : α → β) : Finding α → Finding β
  | .sure f => .sure fun r => h (f r)
  | .open f => .open fun r => (f r).map h

/-- The functions, if all of them are sure. -/
def sures : List (Finding α) → Option (List (Env → α))
  | [] => some []
  | .sure f :: fs => (sures fs).map fun fs => f :: fs
  | .open _ :: _ => none

/-- What all of them find, in one list. -/
def all : List (Finding α) → Finding (List α)
  | [] => .sure fun _ => []
  | f :: fs =>
    match f, all fs with
    | .sure f, .sure g => .sure fun r => f r :: g r
    | f, g => .open fun r => (f.at r).bind fun v => (g.at r).map fun vs => v :: vs

/-- An operator on findings. What the settled parts decide is settled, as in `and` with a false
part. That there is no value is settled only if all parts are. -/
def lift (op : List Fun → Option (Env → Option β)) (fs : List (Finding (Option Value))) :
    Option (Finding (Option β)) :=
  match sures fs with
  | some fs => (op fs).map .sure
  | none => (op (fs.map fun f r => (f.at r).getD none)).map fun g => .open fun r =>
    match g r with
    | some v => some (some v)
    | none => if fs.all fun f => (f.at r).isSome then some none else none

/-- One of two parts. The other one does not have to be settled. -/
def choose (c f g : Finding (Option Value)) : Finding (Option Value) :=
  .open fun r => (c.at r).bind fun
    | some (.bit true) => f.at r
    | some (.bit false) => g.at r
    | _ => some none

/-- An operator with its word. Of `if` and `when`, only the chosen part is needed. -/
def apply (w : Nat) (op : List Fun → Option Fun) (fs : List (Finding (Option Value))) :
    Option (Finding (Option Value)) :=
  match (sures fs).isSome, fs with
  | false, [c, f, g] => if w = w!"if" then some (choose c f g) else lift op fs
  | false, [c, f] => if w = w!"when" then some (choose c f (.sure fun _ => none)) else lift op fs
  | _, fs => lift op fs

end Finding

open Bounds (Guess Estimate Item Clause Interval Claim Gap)

/-- An expression that has been read: its value, and what is known about it while names wait. -/
structure Look where
  value : Finding (Option Value)
  guess : Guess

namespace Look

def constant (v : Value) : Look := ⟨.sure fun _ => some v, fun _ _ => .known (some v)⟩

/-- The value of a name. -/
noncomputable def unknown : Items → Option Look
  | .cons (.word n) .nil => some ⟨.sure fun r => r.lookup n, .name n⟩
  | _ => none

/-- An expression with these names. It is known when all of them are. -/
noncomputable def about (names : List Nat) (value : Finding (Option Value)) (guess : Guess) :
    Look where
  value
  guess g r := Bool.rec (guess g r) ((value.at r).rec .nothing Estimate.settled)
    (ready g.waiting names)

/-- The condition that the expression is true. -/
noncomputable def true (l : Look) (names : List Nat) : Clause where
  names
  holds r := (l.value.at r).map yes
  claim g r := (l.guess g r).yes

/-- The condition that it is not true. -/
noncomputable def other (l : Look) (names : List Nat) : Clause where
  names
  holds r := (l.value.at r).map fun v => !yes v
  claim g r := (l.guess g r).other

/-- The condition that the name `n` is an integer from one number up to another. The two numbers
depend on `names`. -/
noncomputable def within (a b : Look) (n : Nat) (names : List Nat) : Clause where
  names := n :: names
  holds r := (a.value.at r).bind fun a => (b.value.at r).map fun b => (r.lookup n).any (between a b)
  claim g r :=
    ((a.guess g r).atMost (Guess.name n g r)).and ((Guess.name n g r).atMost (b.guess g r))

end Look

/-- The values that a name can have. There is no list if they have no end, or if a range is searched
in the other way. If they are numbers, `start` is an interval for them. The values of a range are
the integers between its two `ends`. If the values are the value of one expression, `guess` is what
is known about it. -/
structure Pool where
  values : Option (Finding (List Value))
  start : Option Interval := none
  ends : Option (Look × Look) := none
  guess : Option Guess := none

/-- The same values for a search in the other way. All integers take the place of a range, and its
two ends become a condition. If the name stands for an expression, the search does not look into it
before the name has its value. -/
def Pool.other (p : Pool) : Pool :=
  match p.ends with
  | some e => { values := none, start := some ⟨none, none, true⟩, ends := some e }
  | none => { p with guess := none }

/-- A name, the names on which its values depend and the values. -/
structure Unknown where
  name : Nat
  names : List Nat
  pool : Pool

namespace Unknown

/-- The condition that a name is in its range. -/
noncomputable def within (u : Unknown) : Option Clause :=
  u.pool.ends.map fun e => e.1.within e.2 u.name u.names

/-- The same, if the search has to test it: there is no list of the values. -/
noncomputable def limit (u : Unknown) : Option Clause :=
  if u.pool.values.isSome then none else u.within

end Unknown

/-- A part of a rule. -/
structure Piece where
  names : List Nat
  look : Look

/-- The names with their values, if these are sure and can be listed. -/
def plain : List Unknown → Option (List Choice)
  | [] => some []
  | u :: us =>
    match u.pool.values with
    | some (.sure vs) => (plain us).map fun cs => ⟨u.name, u.names, vs⟩ :: cs
    | _ => none

/-- The parts, if they are sure. -/
def plainParts : List Piece → Option (List Part)
  | [] => some []
  | p :: ps =>
    match p.look.value with
    | .sure f => (plainParts ps).map fun ps => ⟨p.names, f⟩ :: ps
    | _ => none

/-- A search that settles everything. -/
def direct (us : List Unknown) (ps : List Piece) : Option (Env → List Env) :=
  match plain us, plainParts ps with
  | some cs, some ps => search cs ps
  | _, _ => none

noncomputable def Unknown.item (u : Unknown) : Item where
  name := u.name
  names := u.names
  values := u.pool.values.map Finding.at
  start := u.pool.start
  claim := if u.pool.values.isSome then u.within.map Clause.claim else none
  guess := u.pool.guess

/-- A search with limits that can leave something open, with some more conditions. -/
noncomputable def seek (us : List Unknown) (ps : List Piece) (more : List Clause) :
    Env → List (Option Env) :=
  Bounds.solve (us.map Unknown.item)
    (us.filterMap Unknown.limit ++ ps.map (fun p => p.look.true p.names) ++ more)

/-- The values of an expression in some rows, if all of them are settled. -/
def observe {α : Type} (e : Finding (Option α)) (ys : List Env) : Option (List (Option α)) :=
  if ys.all fun y => (e.at y).isSome then some (ys.map fun y => (e.at y).getD none) else none

/-- The set of the tuples `es` at all solutions. -/
noncomputable def assemble (us : List Unknown) (ps : List Piece) (es : List Piece) :
    Option (Finding (Option Value)) :=
  (Finding.lift (fun fs => some fun r => (values fs r).bind Members.parts)
    (es.map fun e => e.look.value)).map fun e =>
    match direct us ps, e with
    | some find, .sure e => .sure fun r => Members.gathered ((find r).map e)
    | _, e => .open fun r =>
      (Bounds.allRows (seek us ps [] r)).bind fun ys => (observe e ys).map Members.gathered

/-- The answer to a question about other unknowns: a search, then a summary of what it found. -/
noncomputable def reckon (w : Nat) (us : List Unknown) (ps : List Piece) (es : List Piece) :
    Option (Finding (Option Value)) :=
  if (us.map Unknown.name).Nodup then
    if w = w!"set" then if es.isEmpty then none else assemble us ps es
    else match direct us ps, Finding.sures (es.map fun e => e.look.value) with
    | some find, some [] => (counters.lookup w).map fun g => .sure fun r => g (find r)
    | some find, some [e] => (observers.lookup w).map fun g => .sure fun r => g ((find r).map e)
    | _, _ =>
      match es with
      | [] =>
        if w = w!"exists" then
          some (.open fun r => (Bounds.anyRow (seek us ps [] r)).map fun b => some (.bit b))
        else (counters.lookup w).map fun g =>
          .open fun r => (Bounds.allRows (seek us ps [] r)).map g
      | [e] =>
        if w = w!"prove" then
          some (.open fun r => (Bounds.anyRow (seek us ps [e.look.other e.names] r)).map fun b =>
            some (.bit !b))
        else (observers.lookup w).map fun g => .open fun r =>
          (Bounds.allRows (seek us ps [] r)).bind fun ys => (observe e.look.value ys).map g
      | _ => none
  else none

/-- A family with a calculation that finds its results. -/
structure Solver extends Family where
  run : Items → Option Reading.Values
  exact : read = run

/-- What a calculation can use: families with their calculations, questions of the dictionary with
the answers that certificates prove, and the names that are searched in the other way (`Pool.other`),
each with its domain. -/
structure Tools where
  solvers : List Solver
  facts : List Fact
  others : List Fields

/-- What the solvers are about. -/
def families (library : Tools) : List Family := library.solvers.map Solver.toFamily

variable (library : Tools)

/-- Whether a name with this domain is searched in the other way. -/
def Tools.turns (n : Nat) (d : Data) : Bool := library.others.any (sameFields (.cons n d .nil))

/-- The solver for a family. -/
def solver (w : Nat) : Option Solver := library.solvers.find? fun f => f.word == w

/-- The solver for the family in `{"from": [family, …]}` and the arguments. -/
def supply : Items → Option (Solver × Items)
  | .cons (.word w) xs => (solver library w).map fun f => (f, xs)
  | _ => none

variable {library} in
theorem family_solver {w : Nat} : family (families library) w =
    (solver library w).map Solver.toFamily := by
  unfold family families solver
  rw [List.find?_map]; rfl

variable {library} in
theorem source_supply {xs ys : Items} {F : Solver} (h : supply library xs = some (F, ys)) :
    source (families library) xs = some (F.toFamily, ys) := by
  unfold supply at h
  unfold source
  split at h
  · obtain ⟨G, hG, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    simp only [family_solver, hG, Option.map_some]
  · contradiction

/-- The results of a family that are defined. If the family cannot read its arguments in a row,
nothing is settled there. -/
def supplied (read : Items → Option Reading.Values) (xs : Items) : Option (Finding (List Value)) :=
  let defined (vs : Reading.Values) := vs.filterMap fun q => q.map Value.number
  match mentioned xs with
  | [] => (read xs).map fun vs => .sure fun _ => defined vs
  | _ => some <| .open fun r =>
    match fills r xs with
    | some ys => (read ys).map defined
    | none => some []

def elements : Items → List Data
  | .nil => []
  | .cons x xs => x :: elements xs

/-- What is known about an operator, from its parts and what is known about them. -/
noncomputable def guess (w : Nat) (ds : List Data) (fs : List Guess) : Guess :=
  if w = w!"mul" then .product (Bounds.powers (ds.zip fs))
  else ((Bounds.bounders.lookup w).bind fun op => op fs).getD fun _ _ => .nothing

/-- The parts of `x :: l` before the last one, and the last one. -/
def cut {α : Type} : α → List α → List α × α
  | x, [] => ([], x)
  | x, y :: l => (x :: (cut y l).1, (cut y l).2)

/-- The members of a known set. -/
def members : Estimate → Option (List Tuple)
  | .known (some (.set s)) => some s
  | _ => none

/-- What is known about an operator on sets. In `["in", x, …, S]` with a known set `S`, the parts
are a row of a table with its members. -/
noncomputable def limits (w : Nat) : List Guess → Guess
  | f :: fs, g, r =>
    if w = w!"in" then
      match members ((cut f fs).2 g r) with
      | none => .nothing
      | some [] => .truth .never .any .any
      | some s => Guess.table (s.map (List.map Atom.value)) (cut f fs).1 g r
    else .nothing
  | [], _, _ => .nothing

/-- The values in a list, if all of them are settled. -/
noncomputable def gather (fs : List (Finding (Option Value))) (r : Env) : Option (List Value) :=
  if fs.all fun f => (f.at r).isSome then
    some (Members.apart (fs.filterMap fun f => (f.at r).getD none))
  else none

mutual
/-- The value of an expression, and what is known about it. -/
noncomputable def run : Data → Option Look
  | .int i => some (.constant (.int i))
  | .bool b => some (.constant (.bit b))
  | .word w => some (.constant (.word w))
  | .object _ => none
  | .list .nil => none
  | .list (.cons (.word w) xs) =>
    if w = w!"var" then Look.unknown xs else compute w xs
  | .list (.cons _ _) => none

noncomputable def compute (w : Nat) : Items → Option Look
  | .nil => if w = w!"set" then some (.constant (.set [])) else none
  | .cons (.object ds) (.cons d xs) => (unknowns ds).bind fun us => (run d).bind fun rule =>
    (pieces xs).bind fun es =>
      (reckon w us ((split d).getD [⟨mentions d, rule⟩]) es).map fun v =>
        .about (mentioned (.cons (.object ds) (.cons d xs))) v fun _ _ => .nothing
  | .cons (.object fs) .nil =>
    if w = w!"answer" then
      some (.about (pointersIn fs) (.open (given library.facts fs)) fun _ _ => .nothing)
    else none
  | .cons x xs =>
    if w = w!"table" then
      match x, xs with
      | .list es, .cons (.list rs) .nil => (runs es).bind fun fs => (rows rs).bind fun rs =>
        (Finding.lift (fun fs => some (Members.table fs rs)) (fs.map Look.value)).map fun v =>
          .about (mentioned es) v (.table rs (fs.map Look.guess))
      | _, _ => none
    else
      match operators.lookup w with
      | some op => (run x).bind fun f => (runs xs).bind fun fs =>
        (Finding.apply w (Members.quick w op) ((f :: fs).map Look.value)).map fun v =>
          .about (mentioned (.cons x xs)) v
            (guess w (x :: elements xs) ((f :: fs).map Look.guess))
      | none =>
        match Members.operators.lookup w with
        | some op => (run x).bind fun f => (runs xs).bind fun fs =>
          (Finding.lift (fun fs => some fun r => (values fs r).bind op)
            ((f :: fs).map Look.value)).map fun v =>
              .about (mentioned (.cons x xs)) v (limits w ((f :: fs).map Look.guess))
        | none => (solver library w).bind fun f => (supplied f.run (.cons x xs)).map fun vs =>
          .about (mentioned (.cons x xs)) (vs.map only) fun _ _ => .nothing

noncomputable def runs : Items → Option (List Look)
  | .nil => some []
  | .cons x xs => (run x).bind fun f => (runs xs).map fun fs => f :: fs

noncomputable def pieces : Items → Option (List Piece)
  | .nil => some []
  | .cons x xs => (run x).bind fun f => (pieces xs).map fun ps => ⟨mentions x, f⟩ :: ps

/-- The parts of a rule that `and` joins. They can be tested one by one. -/
noncomputable def split : Data → Option (List Piece)
  | .list (.cons (.word w) xs) => if w = w!"and" then splits xs else none
  | _ => none

noncomputable def splits : Items → Option (List Piece)
  | .nil => some []
  | .cons x xs => (run x).bind fun f => (splits xs).map fun ps =>
    (split x).getD [⟨mentions x, f⟩] ++ ps

/-- The values in a domain. -/
noncomputable def pool : Data → Option Pool
  | .word w =>
    if w = w!"integer" then some { values := none, start := some ⟨none, none, true⟩ }
    else if w = w!"rational" then some { values := none, start := some .everything }
    else none
  | .list xs => (runs xs).map fun fs =>
    { values := some <| match Finding.sures (fs.map Look.value) with
        | some fs => .sure fun r => Members.apart (fs.filterMap fun f => f r)
        | none => .open (gather (fs.map Look.value))
      guess := match fs with
        | [f] => some f.guess
        | _ => none }
  | .object (.cons n (.list xs) .nil) =>
    if n = w!"range" then
      (runs xs).bind fun
      | [a, b] => some {
        values := some <| match a.value, b.value with
          | .sure a, .sure b => .sure fun r => span (a r) (b r)
          | a, b => .open fun r => (a.at r).bind fun a => (b.at r).map fun b => span a b
        start := some ⟨none, none, true⟩
        ends := some (a, b) }
      | _ => none
    else if n = w!"from" then
      (supply library xs).bind fun (f, ys) => (supplied f.run ys).map fun vs =>
        { values := some (vs.map Members.apart), start := some .everything }
    else if n = w!"subset" then
      (pools xs).map fun vs => { values := some ((Finding.all vs).map Members.subsets) }
    else if n = w!"in" then
      (run (.list xs)).map fun f => { values := some (f.value.map Members.singles) }
    else none
  | _ => none

/-- The values in several domains, if all of them are lists. -/
noncomputable def pools : Items → Option (List (Finding (List Value)))
  | .nil => some []
  | .cons d ds => (pool d).bind fun p => p.values.bind fun vs => (pools ds).map fun ls => vs :: ls

noncomputable def unknowns : Fields → Option (List Unknown)
  | .nil => some []
  | .cons n d ds => (pool d).bind fun p => (unknowns ds).map fun us =>
    ⟨n, mentions d, if library.turns n d then p.other else p⟩ :: us
end

end Problema.General
