import Problema.Values
/-!
Settle a whole question in one calculation. `check` tests rows, searches the domains and compares
what it finds with an answer. `check_correct` proves that everything it settles is true of
`meaning`. A domain can be endless: the rule then has to give limits, together with what the
question asks. If nothing gives limits, rows can still be tested.
-/

namespace Problema.General
open Bounds (Claim Clause Completes Estimate Guess)

/-! ### Answers -/

/-- An answer as it is written down. A set of solutions is given by a list. -/
def Answer : Request → Type
  | .all => List Env
  | .count => Option Nat
  | .classify => Ask.Shape
  | .prove _ => Unit
  | _ => Env

/-- What an answer says. -/
def Answer.means : {a : Request} → Answer a → Reply a
  | .one, x | .unique, x | .min _, x | .max _, x | .count, x | .classify, x | .prove _, x => x
  | .all, xs => fun x => List.Mem x xs

/-! ### Tests for one row -/

variable (library : Tools)

/-- `a` and `b`. A part that is false settles it. -/
def also : Option Bool → Option Bool → Option Bool
  | some true, b => b
  | some false, _ => some false
  | none, some false => some false
  | none, _ => none

/-- Whether a test holds for all tuples. -/
noncomputable def every (t : Tuple → Option Bool) : List Tuple → Option Bool
  | [] => some true
  | m :: ms => also (t m) (every t ms)

mutual
/-- Whether a value is in a domain, which can be infinite. -/
noncomputable def admits : Data → Option (Env → Value → Option Bool)
  | .word w =>
    if w = w!"integer" then some fun _ v => some (match v with | .int _ => true | _ => false)
    else if w = w!"rational" then
      some fun _ v => some (match v with
        | .int _ => true
        | .ratio q => !(Nat.beq q.den 1)
        | _ => false)
    else none
  | .list xs => (runs library xs).map fun fs r v =>
    if fs.any fun f => decide (f.value.at r = some (some v)) then some true
    else if fs.all fun f => (f.value.at r).isSome then some false else none
  | .object (.cons n (.list xs) .nil) =>
    if n = w!"range" then
      (runs library xs).bind fun
      | [a, b] => some fun r v =>
        (a.value.at r).bind fun a => (b.value.at r).map fun b => between a b v
      | _ => none
    else if n = w!"from" then
      (supply library xs).bind fun (f, ys) =>
        (supplied f.run ys).map fun vs r v => (vs.at r).map fun vs => decide (v ∈ vs)
    else if n = w!"subset" then
      (crosses xs).map fun t r v =>
        match v with
        | .set ms => also (some (Members.sorted ms)) (every (t r) ms)
        | _ => some false
    else if n = w!"in" then
      (run library (.list xs)).map fun f r v =>
        (f.value.at r).map fun s => decide (v ∈ Members.singles s)
    else none
  | _ => none

/-- Whether a tuple has one value from each of several domains. -/
noncomputable def crosses : Items → Option (Env → Tuple → Option Bool)
  | .nil => some fun _ m => some m.isEmpty
  | .cons d ds => (admits d).bind fun t => (crosses ds).map fun u r m =>
    match m with
    | [] => some false
    | a :: m => also (t r a.value) (u r m)
end

/-- Every name has a value in its domain. The domains see all names in `r`. -/
noncomputable def fits : Fields → Option (Env → Env → Option Bool)
  | .nil => some fun _ x => some x.isEmpty
  | .cons n d ds => (admits library d).bind fun d => (fits ds).map fun row r x =>
    match x with
    | (m, v) :: y => if Nat.beq m n then also (d r v) (row r y) else some false
    | [] => some false

/-! ### Solutions

`hints` are rows that settle something without a search. They count only if each of them
is what it has to be: a certificate shows them to its reader. -/

/-- A test for solutions, all of them if they can be listed, and a search that finds out whether a
further condition excludes all of them. The names in a listed row can have another order. -/
structure Space where
  test : Env → Option Bool
  found : Option (List Env)
  excluded : Clause → Option Bool

/-- The condition is false in every row of the list. -/
noncomputable def refute (c : Clause) : List Env → Option Bool
  | [] => some true
  | y :: ys =>
    match c.holds y with
    | some true => some false
    | some false => refute c ys
    | none => if refute c ys = some false then some false else none

noncomputable def space (ds : Fields) (rule : Data) : Option Space :=
  (fits library ds).bind fun row => (run library rule).bind fun f =>
    (unknowns library ds).map fun us =>
      let ps := (split library rule).getD [⟨mentions rule, f⟩]
      let test x := also (row x x) ((f.value.at x).map yes)
      match direct us ps with
      | some find => ⟨test, some (find []), fun c => refute c (find [])⟩
      | none => ⟨test, Bounds.allRows (seek us ps [] []), fun c =>
          (Bounds.anyRow (seek us ps [c] [])).map fun b => !b⟩

namespace Space
variable (s : Space)

/-- The solutions at which `c` has a value. -/
def only {α : Type} (c : Finding (Option α)) : Space where
  test x := also (s.test x) ((c.at x).map Option.isSome)
  found := s.found.bind fun ys =>
    if ys.all fun y => (c.at y).isSome then
      some (ys.filter fun y => ((c.at y).getD none).isSome) else none
  excluded _ := none

/-- The witness is a solution. Without a witness: there is no solution. -/
def covers : Option Env → Option Bool
  | some w => s.test w
  | none => s.found.map List.isEmpty

/-- There is a solution, such as the one in `hints`. -/
def any : List Env → Option Bool
  | [] => s.found.map fun ys => !ys.isEmpty
  | [x] => if s.test x = some true then some true else none
  | _ => none

/-- Two different solutions. -/
def two (x y : Env) : Bool :=
  decide (s.test x = some true) && decide (s.test y = some true) && decide (x ≠ y)

/-- There is exactly one solution. Two different ones in `hints` refute it. -/
def single : List Env → Option Bool
  | [] => s.found.map fun
    | [_] => true
    | _ => false
  | [x, y] => if s.two x y then some false else none
  | _ => none

/-- The list has all solutions, in the order of the search, and nothing else. A row in
`hints` that is only a solution or only in the list refutes it. -/
def lists (ns : List Nat) (xs : List Env) : List Env → Option Bool
  | [] => s.found.bind fun ys => if ys.map (arrange ns) = xs then some true else none
  | [x] => (s.test x).bind fun b => if b != decide (x ∈ xs) then some false else none
  | _ => none

/-- There are exactly this many solutions. Rows in `hints` are of no use here. -/
noncomputable def count (n : Option Nat) : List Env → Option Bool
  | [] => s.found.bind fun ys => if n = some (size 0 ys) then some true else none
  | _ => none

/-- Whether `hints` is empty or has two different solutions. -/
def pair : List Env → Bool
  | [] => true
  | [x, y] => s.two x y
  | _ => false

/-- The number of solutions is of this kind. -/
def shape (t : Ask.Shape) (hints : List Env) : Option Bool :=
  if s.pair hints then
    s.found.bind fun ys =>
      match ys, t with
      | [], .empty | [_], .singleton | _ :: _ :: _, .boundedMany => some true
      | _, _ => none
  else none

/-- No solution satisfies the condition. A solution in `hints` that does refutes it. -/
noncomputable def without (c : Clause) : List Env → Option Bool
  | [] => s.excluded c
  | [y] => if s.test y = some true ∧ c.holds y = some true then some false else none
  | _ => none

/-- `x` is a solution, and no other solution has a better cost. A row in `hints` with a
better cost refutes it. -/
noncomputable def best (c : Finding (Option (List Rat))) (better : List Rat → Clause)
    (hints : List Env) (x : Env) : Option Bool :=
  (c.at x).bind fun
  | none => some false
  | some v => (s.test x).bind fun b => if b then s.without (better v) hints else some false

end Space

/-- A cost: the numbers that are compared, and what is known about the first of them. -/
structure Price where
  cost : Finding (Option (List Rat))
  first : Guess
  names : List Nat
  single : Bool

/-- The numbers in `["tuple", a, b]`, or the only one. -/
noncomputable def price (d : Data) : Option Price :=
  let numbers (fs : List Fun) (r : Env) := (values fs r).bind fun vs => vs.mapM Value.rational
  let all (fs : List Look) (names : List Nat) : Option Price :=
    (Finding.lift (fun fs => some (numbers fs)) (fs.map Look.value)).map fun c =>
      ⟨c, ((fs.map Look.guess).head?).getD fun _ _ => .nothing, names, fs.length = 1⟩
  match d with
  | e!["tuple" | xs] => (runs library xs).bind fun fs => all fs (mentioned xs)
  | d => (run library d).bind fun f => all [f] (mentions d)

/-- The condition that a cost is better than `v`. If there are several numbers, the first one is
not worse. -/
noncomputable def Price.better (p : Price) (least : Bool) (v : List Rat) : Clause where
  names := p.names
  holds r := (p.cost.at r).map fun
    | some w => if least then !decide (v ≤ w) else !decide (w ≤ v)
    | none => false
  claim g r :=
    match v with
    | [] => .any
    | q :: _ =>
      let first := p.first g r
      let bound := Estimate.known (some (.number q))
      if least then (Estimate.order (.less p.single) (.less p.single) first bound).yes
      else (Estimate.order (.less p.single) (.less p.single) bound first).yes

/-- What a calculation has settled. `none` means that it has not. -/
structure Verdict where
  /-- The witness is a solution. Without a witness: there is no solution. -/
  covered : Option Bool
  /-- The question has an answer. -/
  coherent : Option Bool
  /-- The given answer is right. -/
  valid : Option Bool
  deriving DecidableEq

/-- An optimum exists if the given one is right, or if some solution has a cost. -/
noncomputable def optimum (s : Space) (least : Bool) (p : Price) (w : Option Env)
    (hints : List Env) (a : Option Env) : Verdict :=
  match a.bind (s.best p.cost (p.better least) hints) with
  | some true => ⟨(s.only p.cost).covers w, some true, some true⟩
  | v => ⟨(s.only p.cost).covers w, (s.only p.cost).any [], v⟩

noncomputable def judge (ns : List Nat) (s : Space) (w : Option Env) (hints : List Env) :
    (a : Request) → Option (Answer a) → Option Verdict
  | .one, a => some ⟨s.covers w, s.any hints, a.bind s.test⟩
  | .unique, a => some ⟨s.covers w, s.single hints, a.bind s.test⟩
  | .all, a => some ⟨s.covers w, some true, a.bind fun xs => s.lists ns xs hints⟩
  | .count, a => some ⟨s.covers w, some true, a.bind fun n => s.count n hints⟩
  | .classify, a => some ⟨s.covers w, some true, a.bind fun t => s.shape t hints⟩
  | .min c, a => (price library c).map fun c => optimum s true c w hints a
  | .max c, a => (price library c).map fun c => optimum s false c w hints a
  | .prove c, a => (run library c).map fun f =>
    match s.without (f.other (mentions c)) hints with
    | some b => ⟨s.covers w, some b, a.map fun _ => b⟩
    | none => ⟨s.covers w, none, none⟩

/-- With the numbers in one of the `samples`, a family can read its arguments and a question of
the dictionary has a meaning. -/
noncomputable def readable (samples : List Env) : Data → Bool
  | .list (.cons (.word w) xs) =>
    match asked (.cons (.word w) xs) with
    | some fs => samples.any fun r => numeric r &&
      ((pointIn r fs).any fun ds => (Statement.ofJson (.object ds)).any fun q =>
        (@Problema.meaning ⟨[]⟩ q).isSome)
    | none => (mentioned xs).isEmpty || (solver library w).any fun f =>
      samples.any fun r => numeric r && ((fills r xs).bind f.run).isSome
  | _ => false

/-- Settle a question: test the witness, find out whether there is an answer and check the
given one. For each family with names in its arguments and for each question of the dictionary,
`samples` has a row that makes them readable. -/
noncomputable def check (samples : List Env) (q : Statement) (w : Option Env)
    (a : Option (Answer q.request)) (hints : List Env) : Option Verdict :=
  match q.scope with
  | .named ds =>
    if declared ds q.rule q.request && (used ds q.rule q.request).all
      (readable library samples) then
      (space library ds q.rule).bind fun s => judge library (Fields.names ds) s w hints q.request a
    else none
  | _ => none

/-! ### What the calculation settles is true -/

/-- What is known says whether `p` holds. -/
def Tells (b : Option Bool) (p : Prop) : Prop := ∀ c, b = some c → (p ↔ c = true)

theorem Tells.none {p : Prop} : Tells none p := nofun

theorem Tells.some {p : Prop} {c : Bool} (h : p ↔ c = true) : Tells (some c) p := by
  rintro _ ⟨⟩; exact h

theorem Tells.congr {p q : Prop} {b : Option Bool} (h : Tells b p) (e : q ↔ p) : Tells b q :=
  fun c hc => e.trans (h c hc)

theorem Tells.map {α : Type} {a : Option α} {f : α → Bool} {p : Prop}
    (h : ∀ v, a = Option.some v → (p ↔ f v = true)) : Tells (a.map f) p := by
  rintro _ e
  obtain ⟨v, k, rfl⟩ := Option.map_eq_some_iff.mp e
  exact h v k

theorem Tells.also {a b : Option Bool} {p q : Prop} (h : Tells a p) (k : Tells b q) :
    Tells (also a b) (p ∧ q) := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _
  · exact .none
  · exact .some ⟨fun e => (k _ rfl).mp e.2, nofun⟩
  · exact .none
  iterate 3 exact .some ⟨fun e => (h _ rfl).mp e.1, nofun⟩
  · exact .none
  · exact .some ⟨fun e => (k _ rfl).mp e.2, nofun⟩
  · exact .some ⟨fun _ => rfl, fun _ => ⟨(h _ rfl).mpr rfl, (k _ rfl).mpr rfl⟩⟩

variable {library : Tools}

theorem number_or (v : Value) : (∃ q, v = .number q) ↔ (match v with
    | .int _ => true | .ratio q => !(Nat.beq q.den 1) | _ => false) = true := by
  cases v with
  | int i => simp only [iff_true]; exact ⟨i, (number_int i).symm⟩
  | ratio q =>
    rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
    constructor
    · rintro ⟨p, hp⟩
      unfold Value.number at hp
      split at hp
      · cases hp
      · next ne => cases hp; exact ne
    · intro ne; exact ⟨q, by unfold Value.number; rw [ite_eq_right ne]⟩
  | bit _ | word _ | tuple _ | set _ =>
    simp only [Bool.false_eq_true, iff_false]
    rintro ⟨p, hp⟩; unfold Value.number at hp; split at hp <;> cases hp

theorem every_tells {t : Tuple → Option Bool} {p : Tuple → Prop} (h : ∀ m, Tells (t m) (p m)) :
    (ms : List Tuple) → Tells (every t ms) (∀ m ∈ ms, p m)
  | [] => .some (iff_of_true (List.forall_mem_nil _) rfl)
  | m :: ms => ((h m).also (every_tells h ms)).congr List.forall_mem_cons

mutual
theorem admits_correct : (d : Data) → {t : Env → Value → Option Bool} → admits library d = some t →
    ∃ D, domain (families library) d = some D ∧ ∀ r v, Tells (t r v) (D r v)
  | .word w, _, h => by
    rw [admits] at h
    rw [domain]
    split at h
    · next hw =>
      cases h
      rw [ite_eq_left hw]
      refine ⟨_, rfl, fun _ v => .some ?_⟩
      cases v <;> simp
    · next hw =>
      rw [ite_eq_right hw]
      split at h
      · next hw => cases h; rw [ite_eq_left hw]; exact ⟨_, rfl, fun _ v => .some (number_or v)⟩
      · contradiction
  | .list xs, _, h => by
    rw [admits] at h
    obtain ⟨ls, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨L, rfl, ht, hL⟩ := runs_right xs hl
    refine ⟨_, by rw [domain, ht]; rfl, fun r v => ?_⟩
    dsimp only
    split
    · next h =>
      obtain ⟨l, m, h⟩ := List.any_eq_true.mp h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m
      exact .some ⟨fun _ => rfl, fun _ => ⟨p.2, List.mem_map_of_mem hp,
        (hL p hp).value.at (of_decide_eq_true h)⟩⟩
    · next no =>
      split
      · next all =>
        refine .some ⟨?_, nofun⟩
        rintro ⟨f, m, e⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m
        have m' := List.mem_map_of_mem (f := Prod.fst) hp
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all _ m')
        rw [(hL p hp).value.at hu] at e
        exact absurd (List.any_eq_true.mpr ⟨_, m', decide_eq_true (e ▸ hu)⟩) no
      · exact .none
  | .object (.cons n (.list xs) .nil), _, h => by
    rw [admits] at h
    rw [domain]
    split at h
    · next hn =>
      rw [ite_eq_left hn]
      obtain ⟨ls, hl, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨L, rfl, ht, hL⟩ := runs_right xs hl
      rw [ht]
      match L, h with
      | [(a, f), (b, g)], h =>
        cases h
        refine ⟨_, rfl, fun r v c hc => ?_⟩
        obtain ⟨x, hx, hc⟩ := Option.bind_eq_some_iff.mp hc
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hc
        have h1 : f r = x := (hL _ (.head _)).value.at hx
        have h2 : g r = y := (hL _ (.tail _ (.head _))).value.at hy
        exact h1 ▸ h2 ▸ between_iff.symm
    · next hn =>
      rw [ite_eq_right hn]
      split at h
      · next hm =>
        rw [ite_eq_left hm]
        obtain ⟨⟨F, ys⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨vs, hv, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨g, hg, k⟩ := supplied_right hv
        rw [source_supply hs]
        refine ⟨_, by rw [Option.bind_some]; dsimp only; rw [F.exact, hg]; rfl, fun r v =>
          .map fun us hu => ?_⟩
        rcases (k r us hu).1 with e | ⟨e, rfl⟩ <;> simp [e]
      · next hm =>
        rw [ite_eq_right hm]
        split at h
        · next hs =>
          obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨Ds, ha, right⟩ := crosses_correct xs ht
          refine ⟨_, by rw [ite_eq_left hs, ha]; rfl, fun r v => ?_⟩
          dsimp only
          split
          · next ms =>
            refine ((Tells.some (Members.sorted_iff ms).symm).also (every_tells (right r) ms)).congr
              ⟨?_, fun h => ⟨ms, rfl, h⟩⟩
            rintro ⟨_, ⟨⟩, h⟩
            exact h
          · next no => exact .some ⟨fun ⟨ms, e, _⟩ => (no ms e).elim, nofun⟩
        · next hs =>
          split at h
          · next hi =>
            obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨f, hf, right⟩ := run_correct (.list xs) hl
            refine ⟨_, by rw [ite_eq_right hs, ite_eq_left hi, hf]; rfl, fun r v =>
              .map fun u hu => ?_⟩
            dsimp only
            rw [right.at hu, decide_eq_true_iff]
            exact ((Members.singles_right u).2 v).symm
          · contradiction
  | .int _, _, h => by simp [admits] at h
  | .bool _, _, h => by simp [admits] at h
  | .object .nil, _, h => by simp [admits] at h
  | .object (.cons _ (.word _) _), _, h => by simp [admits] at h
  | .object (.cons _ (.int _) _), _, h => by simp [admits] at h
  | .object (.cons _ (.bool _) _), _, h => by simp [admits] at h
  | .object (.cons _ (.object _) _), _, h => by simp [admits] at h
  | .object (.cons _ (.list _) (.cons _ _ _)), _, h => by simp [admits] at h

theorem crosses_correct : (ds : Items) → {t : Env → Tuple → Option Bool} →
    crosses library ds = some t →
    ∃ Ds, axes (families library) ds = some Ds ∧ ∀ r m, Tells (t r m) (Across Ds r m)
  | .nil, _, h => by
    rw [crosses] at h
    cases h
    exact ⟨[], by rw [axes], fun _ m => .some (by cases m <;> simp [Across])⟩
  | .cons d ds, _, h => by
    rw [crosses] at h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨D, hD, first⟩ := admits_correct d ht
    obtain ⟨Ds, ha, rest⟩ := crosses_correct ds hu
    refine ⟨D :: Ds, by rw [axes, hD, ha]; rfl, fun r m => ?_⟩
    cases m with
    | nil => exact .some ⟨nofun, nofun⟩
    | cons a m => exact (first r a.value).also (rest r m)
end

theorem fits_correct : (ds : Fields) → {t : Env → Env → Option Bool} → fits library ds = some t →
    ∃ row, frame (families library) ds = some row ∧ ∀ r x, Tells (t r x) (row r x)
  | .nil, _, h => by
    rw [fits] at h
    cases h
    exact ⟨_, by rw [frame], fun _ x => .some (by simp)⟩
  | .cons n d ds, _, h => by
    rw [fits] at h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨D, hD, same⟩ := admits_correct d ht
    obtain ⟨row, hrow, rest⟩ := fits_correct ds hu
    refine ⟨_, by rw [frame, hD, hrow]; rfl, fun r x => ?_⟩
    cases x with
    | nil => exact .some (by simp)
    | cons p y =>
      obtain ⟨m, v⟩ := p
      dsimp only
      split
      · next e =>
        cases Nat.eq_of_beq_eq_true e
        refine ((same r v).also (rest r y)).congr ⟨?_, fun h => ⟨_, _, rfl, h⟩⟩
        rintro ⟨_, _, ⟨⟩, h⟩
        exact h
      · next e =>
        refine .some ⟨?_, nofun⟩
        rintro ⟨_, _, ⟨⟩, -⟩
        exact absurd (Nat.beq_refl _) e

theorem distinct_nodup : {ns : List Nat} → Reading.distinct ns = true → ns.Nodup
  | [], _ => .nil
  | n :: ns, h => by
    rw [Reading.distinct, Bool.and_eq_true, List.all_eq_true] at h
    refine List.nodup_cons.mpr ⟨fun m => ?_, distinct_nodup h.2⟩
    have := h.1 n m
    simp at this

section
variable {ns : List Nat} {p : Env → Prop}

/-- An entry in a list of solutions and the solution itself. -/
theorem Listed.entry {ys : List Env} (l : Listed ns p [] ys) {α : Type} {c : Env → α}
    (hc : ∀ a b : Env, (∀ n, a.lookup n = b.lookup n) → c a = c b) {y : Env} (hy : y ∈ ys) :
    c (arrange ns y) = c y :=
  hc _ _ fun n => by have := l.same y hy n; rwa [List.append_nil] at this

/-- The solutions as a finite domain. -/
def Listed.domain {ys : List Env} (l : Listed ns p [] ys) : Domain Env :=
  ⟨p, ys.map (arrange ns), l.mem, l.once⟩

theorem Listed.nonempty {ys : List Env} (l : Listed ns p [] ys) :
    (∃ x, p x) ↔ ys.isEmpty = false := by
  simp only [← l.mem]
  cases ys <;> simp

end

namespace Space

/-- The tests and the search are right about the solutions `p`. -/
structure Exact (s : Space) (ns : List Nat) (p : Env → Prop) : Prop where
  test : ∀ x, Tells (s.test x) (p x)
  found : ∀ ys, s.found = some ys → Listed ns p [] ys
  excluded : ∀ (c : Clause) P, c.Right P → Tells (s.excluded c) (∀ x, p x → ¬ P x)

variable {s : Space} {ns : List Nat} {p : Env → Prop}

theorem Exact.only {α : Type} {f : Finding (Option α)} {c : Env → Option α} (e : s.Exact ns p)
    (right : f.Right c) (hc : ∀ a b : Env, (∀ n, a.lookup n = b.lookup n) → c a = c b) :
    (s.only f).Exact ns fun x => p x ∧ (c x).isSome := by
  refine ⟨fun x => (e.test x).also (.map fun v hv => ?_), fun zs h => ?_, fun _ _ _ => .none⟩
  · rw [right.at hv]
  · obtain ⟨ys, hy, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next all =>
      cases h
      have l := e.found ys hy
      have value : ∀ y ∈ ys, (f.at y).getD none = c y := fun y m => by
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all y m)
        rw [hv, right.at hv]; rfl
      refine ⟨l.once.sublist (List.filter_sublist.map _), fun x => ?_, fun y m => l.same y
        (List.mem_filter.mp m).1⟩
      rw [← l.mem]
      simp only [List.mem_map, List.mem_filter]
      constructor
      · rintro ⟨y, ⟨m, k⟩, rfl⟩
        exact ⟨⟨y, m, rfl⟩, by rwa [l.entry hc m, ← value y m]⟩
      · rintro ⟨⟨y, m, rfl⟩, k⟩
        exact ⟨y, ⟨m, by rwa [l.entry hc m, ← value y m] at k⟩, rfl⟩
    · nomatch h

theorem Exact.covers (e : s.Exact ns p) (w : Option Env) : Tells (s.covers w) (Coverage p w) := by
  cases w with
  | some w => exact e.test w
  | none =>
    intro c h
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    show (¬ ∃ x, p x) ↔ _
    rw [(e.found ys hy).nonempty, Bool.not_eq_false]

theorem Exact.any (e : s.Exact ns p) (hints : List Env) : Tells (s.any hints) (∃ x, p x) := by
  unfold Space.any
  split
  · intro c h
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [(e.found ys hy).nonempty, Bool.not_eq_true']
  · next x =>
    split
    · next h => exact .some ⟨fun _ => rfl, fun _ => ⟨x, (e.test x _ h).mpr rfl⟩⟩
    · exact .none
  · exact .none

theorem Exact.single (e : s.Exact ns p) (hints : List Env) :
    Tells (s.single hints) (∃ x, p x ∧ ∀ y, p y → y = x) := by
  unfold Space.single
  split
  · intro c h
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    have l := e.found ys hy
    refine (l.domain.unique_iff).trans ?_
    show (ys.map (arrange ns)).length = 1 ↔ _
    rw [List.length_map]
    match ys with
    | [] => simp
    | [_] => simp
    | _ :: _ :: _ => simp
  · next x y =>
    split
    · next h =>
      simp only [two, Bool.and_eq_true, decide_eq_true_iff] at h
      have hx := (e.test x _ h.1.1).mpr rfl
      have hy := (e.test y _ h.1.2).mpr rfl
      exact .some ⟨fun ⟨z, _, only⟩ => absurd ((only x hx).trans (only y hy).symm) h.2, nofun⟩
    · exact .none
  · exact .none

theorem Exact.lists (e : s.Exact ns p) (xs hints : List Env) :
    Tells (s.lists ns xs hints) (∀ x, List.Mem x xs ↔ p x) := by
  unfold Space.lists
  split
  · intro c h
    obtain ⟨ys, hy, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next eq =>
      cases h
      exact ⟨fun _ => rfl, fun _ x => eq ▸ (e.found ys hy).mem x⟩
    · contradiction
  · next x =>
    intro c h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next hx =>
      cases h
      refine ⟨fun all => ?_, nofun⟩
      have : b = decide (x ∈ xs) := by
        rw [Bool.eq_iff_iff, decide_eq_true_iff, ← e.test x b hb]; exact (all x).symm
      simp [this] at hx
    · contradiction
  · exact .none

theorem Exact.count (e : s.Exact ns p) (n : Option Nat) (hints : List Env) :
    Tells (s.count n hints) ((Ask.count p).valid n) := by
  unfold Space.count
  split
  case h_2 => exact .none
  intro c h
  obtain ⟨ys, hy, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · next eq =>
    cases h
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    rw [eq, size_eq, Nat.zero_add, ← List.length_map (arrange ns)]
    exact (e.found ys hy).domain.count _ rfl
  · contradiction

theorem Exact.shape (e : s.Exact ns p) (t : Ask.Shape) (hints : List Env) :
    Tells (s.shape t hints) ((classifySize p).valid t) := by
  unfold Space.shape
  split
  case isFalse => exact .none
  intro c h
  obtain ⟨ys, hy, h⟩ := Option.bind_eq_some_iff.mp h
  have n := (e.found ys hy).domain.count _ rfl
  have : (e.found ys hy).domain.values.length = ys.length := List.length_map _
  rw [this] at n
  split at h
  · cases h; exact ⟨fun _ => rfl, fun _ => ⟨_, n, rfl⟩⟩
  · cases h; exact ⟨fun _ => rfl, fun _ => ⟨_, n, rfl⟩⟩
  · cases h; exact ⟨fun _ => rfl, fun _ => ⟨_, n, rfl⟩⟩
  · contradiction

/-- No solution makes the condition true. -/
theorem Exact.without (e : s.Exact ns p) {c : Clause} {P : Env → Prop} (hc : c.Right P)
    (hints : List Env) : Tells (s.without c hints) (∀ x, p x → ¬ P x) := by
  unfold Space.without
  split
  · exact e.excluded c P hc
  · next y =>
    split
    · next h =>
      exact .some
        ⟨fun all => absurd ((hc.holds y _ h.2).mpr rfl) (all y ((e.test y _ h.1).mpr rfl)),
        nofun⟩
    · exact .none
  · exact .none

/-- `le` is the relation between two costs, and `better` is the condition that it does not hold. -/
theorem Exact.best (e : s.Exact ns p) {f : Finding (Option (List Rat))}
    {c : Env → Option (List Rat)} (right : f.Right c) {le : List Rat → List Rat → Prop}
    {better : List Rat → Clause}
    (hb : ∀ v, (∃ x, c x = some v) → (better v).Right fun y => ∃ w, c y = some w ∧ ¬ le v w)
    (hints : List Env) (x : Env) :
    Tells (s.best f better hints x) ((p x ∧ (c x).isSome) ∧ ∀ y, p y ∧ (c y).isSome →
      le ((c x).getD []) ((c y).getD [])) := by
  intro b h
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
  have hv := right.at hv
  cases v with
  | none => cases h; rw [hv]; exact ⟨fun h => (nomatch h.1.2), nofun⟩
  | some v =>
    obtain ⟨b, ht, h⟩ := Option.bind_eq_some_iff.mp h
    have ht := e.test x b ht
    cases b with
    | false => cases h; exact ⟨fun h => (nomatch ht.mp h.1.1), nofun⟩
    | true =>
      refine Iff.trans ?_ (e.without (hb v ⟨x, hv⟩) hints _ h)
      rw [hv]
      simp only [Option.isSome_some, and_true, ht.mpr rfl, true_and, Option.getD_some]
      constructor
      · rintro all y hy ⟨w, hw, no⟩
        have := all y ⟨hy, by rw [hw]; rfl⟩
        rw [hw] at this
        exact no this
      · rintro all y ⟨hy, k⟩
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp k
        rw [hw]
        exact Classical.byContradiction fun no => all y hy ⟨w, hw, no⟩

end Space

/-- A condition is false in every solution of a list. -/
theorem refute_correct {c : Clause} {P : Env → Prop} (hc : c.Right P) : (ys : List Env) →
    Tells (refute c ys) (∀ y ∈ ys, ¬ P y)
  | [] => .some ⟨fun _ => rfl, fun _ => List.forall_mem_nil _⟩
  | y :: ys => by
    have ih := refute_correct hc ys
    rw [refute]
    split
    · next h => exact .some ⟨fun all => absurd ((hc.holds y _ h).mpr rfl) (all y (.head _)), nofun⟩
    · next h =>
      exact ih.congr ⟨fun all z m => all z (.tail _ m), fun all =>
        List.forall_mem_cons.mpr ⟨fun k => (nomatch (hc.holds y _ h).mp k), all⟩⟩
    · split
      · next h =>
        exact .some ⟨fun all => (ih _ h).mp fun z m => all z (.tail _ m), nofun⟩
      · exact .none

theorem space_correct {ds : Fields} {rule : Data} {s : Space} (h : space library ds rule = some s)
    (nd : (Fields.names ds).Nodup) : ∃ row f, frame (families library) ds = some row ∧
      term (families library) rule = some f ∧
      s.Exact (Fields.names ds) fun x => row x x ∧ f x = some (.bit true) := by
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨us, hu, h⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨row, hrow, same⟩ := fits_correct ds ht
  obtain ⟨f, hf, right⟩ := run_right rule hl
  obtain ⟨L, rfl, hrow', hL, names⟩ := unknowns_right ds hu
  obtain ⟨M, hm, hM, all⟩ := split_right rule hl hf right
  cases hrow.symm.trans hrow'
  rw [hm] at h
  rw [← names] at nd ⊢
  have test (x : Env) : Tells (also (t x x) ((l.value.at x).map yes))
      (Row (ranges L) x x ∧ f x = some (.bit true)) :=
    (same x x).also (.map fun v hv => by rw [right.value.at hv, yes_iff])
  have plain (x : Env) : solutions (Row (ranges L)) f [] x ↔
      Row (ranges L) x x ∧ f x = some (.bit true) := by rw [solutions, List.append_nil]
  refine ⟨_, f, hrow, hf, ?_⟩
  dsimp only at h
  split at h
  · next find hd =>
    cases h
    have listed := direct_right hL hM all nd hd []
    rw [funext fun x => propext (plain x)] at listed
    refine ⟨test, fun ys hy => ?_, fun c P hc => ?_⟩
    · cases hy; exact listed
    · refine (refute_correct hc _).congr ⟨fun no y m k => ?_, fun no x hx k => ?_⟩
      · refine no _ ((listed.mem _).mp (List.mem_map_of_mem m)) ?_
        rwa [listed.entry (fun a b e => hc.depends a b fun n _ => e n) m]
      · obtain ⟨y, m, rfl⟩ := List.mem_map.mp ((listed.mem x).mpr hx)
        rw [listed.entry (fun a b e => hc.depends a b fun n _ => e n) m] at k
        exact no y m k
  · cases h
    refine ⟨test, fun ys hy => ?_, fun c P hc => ?_⟩
    · have := (seek_right hL hM all (C := []) (List.forall_mem_nil _) nd []).1 ys hy
      simpa only [and_nothing, plain] using this
    · refine .map fun b hb => ?_
      have := (seek_right hL hM all (C := [(c, P)]) (List.forall_mem_singleton.mpr hc) nd []).2 b hb
      simp only [List.forall_mem_singleton, plain, List.append_nil] at this
      rw [Bool.not_eq_true', ← Bool.not_eq_true, this]
      exact ⟨fun no ⟨x, hx, k⟩ => no x hx k, fun no x hx k => no ⟨x, hx, k⟩⟩

/-! ### Costs -/

/-- What is known about a cost is right. -/
structure Price.Right (p : Price) (c : Env → Option (List Rat)) : Prop where
  cost : p.cost.Right c
  depends : ∀ a b, Agree p.names a b → c a = c b
  first : ∀ g r y, Completes g r y → ∀ w, c y = some w → p.first g r = .nothing ∨
    ∃ v q qs, w = q :: qs ∧ v.rational = some q ∧ (p.first g r).Sound (some v) y
  single : p.single = true → ∀ y w, c y = some w → ∃ q, w = [q]

/-- The values of some expressions as numbers. -/
def numbers (fs : List Fun) (r : Env) : Option (List Rat) :=
  (values fs r).bind fun vs => vs.mapM Value.rational

theorem numbers_cons {f : Fun} {fs : List Fun} {r : Env} {w : List Rat}
    (h : numbers (f :: fs) r = some w) : ∃ v q qs, f r = some v ∧ v.rational = some q ∧
      numbers fs r = some qs ∧ w = q :: qs := by
  obtain ⟨vs, hv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v, hf, hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨vs, hs, rfl⟩ := Option.map_eq_some_iff.mp hv
  rw [mapM_cons] at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨qs, hqs, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  exact ⟨v, q, qs, hf, hq, by rw [numbers, hs]; exact hqs, rfl⟩

theorem numbers_steady : Steady fun fs => some (numbers fs) := by
  intro L g h
  cases h
  exact ⟨_, rfl, fun r => ⟨fun e => ((values_steady L).1 e).bind,
    fun e => congrArg (fun vs : Option (List Value) => vs.bind _) ((values_steady L).2 e)⟩⟩

theorem price_right {L : List (Look × Fun)} (hL : ∀ p ∈ L, p.1.Right p.2) {names : List Nat}
    (dep : ∀ a b, Agree names a b → ∀ f ∈ L.map Prod.snd, f a = f b) {p : Price}
    (h : (Finding.lift (fun fs => some (numbers fs))
      ((L.map Prod.fst).map Look.value)).map (fun c =>
      (⟨c, (((L.map Prod.fst).map Look.guess).head?).getD fun _ _ => .nothing, names,
        (L.map Prod.fst).length = 1⟩ : Price)) = some p) : p.Right (numbers (L.map Prod.snd)) := by
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨f, hf, right⟩ := Finding.lift_right numbers_steady (L.map fun p => (p.1.value, p.2))
    (List.forall_mem_map.mpr fun p m => (hL p m).value) (v := c)
    (by rw [List.map_map] at hc ⊢; exact hc)
  rw [List.map_map] at hf
  cases hf
  refine ⟨right, fun a b e => congrArg (fun vs : Option (List Value) => vs.bind _)
    (values_agree _ (dep a b e)), ?_, ?_⟩
  · intro g r y k w hw
    match L with
    | [] => exact .inl rfl
    | p :: L =>
      obtain ⟨v, q, qs, hv, hq, -, rfl⟩ := numbers_cons hw
      exact .inr ⟨v, q, qs, rfl, hq, hv ▸ (hL p (.head _)).guess g r y k⟩
  · intro one y w hw
    match L, of_decide_eq_true one with
    | [p], _ =>
      obtain ⟨v, q, qs, -, -, k, rfl⟩ := numbers_cons hw
      cases k
      exact ⟨q, rfl⟩

theorem price_correct {d : Data} {p : Price} (h : price library d = some p) :
    ∃ c, cost (families library) d = some c ∧ p.Right c := by
  unfold price at h
  unfold cost
  split at h
  · next xs =>
    obtain ⟨ls, hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨L, rfl, ht, hL⟩ := runs_right xs hl
    refine ⟨_, ?_, price_right hL (fun a b e => terms_agree xs ht e) h⟩
    split
    · next he => cases he; rw [ht]; rfl
    · next no => exact absurd rfl (no _)
  · next no =>
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f, hf, right⟩ := run_right _ hl
    refine ⟨_, ?_, price_right (L := [(l, f)]) (List.forall_mem_singleton.mpr right)
      (fun a b e => List.forall_mem_singleton.mpr (term_agree _ hf e)) h⟩
    split
    · exact absurd rfl (no _)
    · rw [hf]; rfl

theorem Estimate.order_yes {yes no : Bounds.Number → Bounds.Number → Claim}
    {a b : Estimate} {v w : Value} {y : Env} (h : a.Sound (some v) y) (k : b.Sound (some w) y)
    {p q : Rat} (hv : v.rational = some p) (hw : w.rational = some q)
    (step : ∀ {A B}, A.Holds y p → B.Holds y q → (yes A B).Holds y) :
    ((Estimate.order yes no a b).yes).Holds y := by
  refine Estimate.yes_holds (Estimate.withNumber_sound h nofun nofun fun A u p' e hA =>
    Estimate.withNumber_sound k nofun nofun fun B z q' e' hB =>
      ⟨fun _ => step ?_ ?_, nofun, fun h => absurd rfl (h true)⟩)
  · cases e
    rw [rational_number] at hv
    cases hv
    exact hA
  · cases e'
    rw [rational_number] at hw
    cases hw
    exact hB

/-- The first entries of two lists decide, or else the rest. -/
theorem first_less {x y : Rat} {a b : List Rat} : x :: a < y :: b → x < y ∨ x = y ∧ a < b
  | .rel h => .inl h
  | .cons h => .inr ⟨rfl, h⟩

/-- The condition that a cost is better says what it has to. -/
theorem Price.Right.better {p : Price} {c : Env → Option (List Rat)} (h : p.Right c) (least : Bool)
    {v : List Rat} (hv : ∃ x, c x = some v) : (p.better least v).Right fun y =>
      ∃ w, c y = some w ∧ ¬ if least then v ≤ w else w ≤ v where
  depends a b e := by rw [h.depends a b e]
  holds r b e := by
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp e
    rw [h.cost.at hw]
    cases w <;> cases least <;> simp
  claim g r y k := by
    rintro ⟨w, hw, no⟩
    cases v with
    | nil => exact Claim.any_holds
    | cons q vs =>
      have known : Estimate.Sound (.known (some (.number q))) (some (.number q)) y := rfl
      rcases h.first g r y k w hw with e | ⟨u, t, ts, rfl, hu, sound⟩
      · cases least
        · show ((Estimate.order _ _ _ (p.first g r)).yes).Holds y
          rw [e]
          exact Estimate.yes_holds (Estimate.withNumber_sound known nofun nofun fun _ _ _ _ _ =>
            trivial)
        · show ((Estimate.order _ _ (p.first g r) _).yes).Holds y
          rw [e]; exact Claim.any_holds
      · have strict : p.single = true → ts = [] ∧ vs = [] := fun one => by
          obtain ⟨x, hx⟩ := hv
          obtain ⟨_, e⟩ := h.single one x _ hx
          obtain ⟨_, e'⟩ := h.single one y _ hw
          cases e
          cases e'
          exact ⟨rfl, rfl⟩
        cases least with
        | true =>
          have lt := first_less (List.not_le.mp no)
          exact Estimate.order_yes sound known hu (rational_number q) fun hA hB =>
            Claim.less_holds hA hB (lt.elim Rat.le_of_lt fun e => e.1 ▸ Rat.le_refl)
              fun one => lt.elim id fun e => by
                obtain ⟨rfl, rfl⟩ := strict one
                exact absurd e.2 (List.not_lt_nil _)
        | false =>
          have lt := first_less (List.not_le.mp no)
          exact Estimate.order_yes known sound (rational_number q) hu fun hA hB =>
            Claim.less_holds hA hB (lt.elim Rat.le_of_lt fun e => e.1 ▸ Rat.le_refl)
              fun one => lt.elim id fun e => by
                obtain ⟨rfl, rfl⟩ := strict one
                exact absurd e.2 (List.not_lt_nil _)

/-- A list is less than another one only if each third list is above the one or below the other. -/
theorem less_split {a b : List Rat} (h : List.Lex (· < ·) a b) :
    ∀ c : List Rat, List.Lex (· < ·) a c ∨ List.Lex (· < ·) c b := by
  induction h with
  | nil => exact fun c => match c with
    | [] => .inr .nil
    | _ :: _ => .inl .nil
  | @rel x a y b h => exact fun c => match c with
    | [] => .inr .nil
    | z :: c => (Classical.em (x < z)).imp .rel fun no => .rel (Rat.not_le.mp fun le =>
      Rat.not_le.mpr h (Rat.le_trans le (Rat.not_lt.mp no)))
  | @cons x a b h ih => exact fun c => match c with
    | [] => .inr .nil
    | z :: c => by
      by_cases below : x < z
      · exact .inl (.rel below)
      by_cases above : z < x
      · exact .inr (.rel above)
      cases Rat.le_antisymm (Rat.not_lt.mp above) (Rat.not_lt.mp below)
      exact (ih c).imp .cons .cons

/-- Costs in order of priority are compared like words in a dictionary. Lean's own library has this
order too, with proofs that need much more, and a certificate would have to carry it. -/
instance : Std.IsLinearPreorder (List Rat) where
  le_refl a := List.lex_irrefl (fun _ => Rat.lt_irrefl) a
  le_trans _ b _ h k l := (less_split l b).elim k h
  le_total a b := (Classical.em (b < a)).symm.imp_right fun h k =>
    List.lex_irrefl (fun _ => Rat.lt_irrefl) b (List.lex_trans less_trans h k)

/-- Finitely many solutions have a least cost. -/
theorem least_exists {X C : Type} [LE C] [DecidableLE C] [Std.IsLinearPreorder C] (d : Domain X)
    (f : X → C) (h : ∃ x, d.holds x) : (Ask.optimize d.holds f).coherent := by
  obtain ⟨x, hx⟩ := h
  have m := (d.mem x).mpr hx
  match e : d.values with
  | [] => rw [e] at m; nomatch m
  | y :: ys =>
    obtain ⟨hm, hl⟩ := Domain.best_spec f ys y
    exact ⟨_, d.member _ (e ▸ hm), fun z hz => hl z (e ▸ (d.mem z).mpr hz)⟩

open scoped Std.OppositeOrderInstances in
/-- Finitely many solutions have a greatest cost. -/
theorem greatest_exists {X C : Type} [i : LE C] [DecidableLE C] [Std.IsLinearPreorder C] [Reverse C]
    (d : Domain X) (f : X → C) (h : ∃ x, d.holds x) : (Ask.greatest d.holds f).coherent := by
  obtain ⟨x, hx, hl⟩ := @least_exists X C i.opposite inferInstance inferInstance d f h
  exact ⟨x, (Ask.greatest_iff _ _ _).mpr ⟨hx, fun y hy => LE.le_opposite_iff.mp (hl y hy)⟩⟩

/-- An optimum among the solutions that have a cost. `P` is the question about them. -/
theorem optimum_correct {s : Space} {ns : List Nat} {p : Env → Prop} (e : s.Exact ns p)
    {d : Price} {c : Env → Option (List Rat)} (right : d.Right c) (least : Bool) {w : Option Env}
    {hints : List Env} {a : Option Env} (P : (Env → Prop) → Problem Env)
    (hP : ∀ q, (P q).coherent ↔ ∃ x, (P q).valid x)
    (valid : ∀ q x, (P q).valid x ↔ q x ∧ ∀ y, q y →
      if least then (c x).getD [] ≤ (c y).getD [] else (c y).getD [] ≤ (c x).getD [])
    (exist : ∀ d : Domain Env, (∃ x, d.holds x) → (P d.holds).coherent) :
    let q := fun x => p x ∧ (c x).isSome
    Tells (optimum s least d w hints a).covered (Coverage q w) ∧
      Tells (optimum s least d w hints a).coherent (P q).coherent ∧
      ∀ x, a = some x → Tells (optimum s least d w hints a).valid ((P q).valid x) := by
  intro q
  have only := e.only right.cost fun a b k => right.depends a b fun n _ => k n
  have best (x : Env) : Tells (s.best d.cost (d.better least) hints x) ((P q).valid x) :=
    (e.best right.cost (le := fun v w => if least then v ≤ w else w ≤ v)
      (fun _ hv => right.better least hv) hints x).congr (valid q x)
  unfold optimum
  split
  · next h =>
    obtain ⟨x, rfl, hx⟩ := Option.bind_eq_some_iff.mp h
    have ok := (best x _ hx).mpr rfl
    refine ⟨only.covers w, .some ⟨fun _ => rfl, fun _ => (hP q).mpr ⟨x, ok⟩⟩, ?_⟩
    rintro _ ⟨⟩
    exact .some ⟨fun _ => rfl, fun _ => ok⟩
  · refine ⟨only.covers w, fun b hb => ?_, fun x hx => ?_⟩
    · refine Iff.trans ?_ (only.any [] b hb)
      refine ⟨fun h => ((hP q).mp h).elim fun x hx => ⟨x, ((valid q x).mp hx).1⟩, fun h => ?_⟩
      obtain ⟨ys, hy, -⟩ := Option.map_eq_some_iff.mp hb
      exact exist (only.found ys hy).domain h
    · subst hx; exact best x

theorem judge_correct {s : Space} {ns : List Nat} {row : Env → Prop} {rule : Fun}
    (e : s.Exact ns fun x => row x ∧ rule x = some (.bit true)) {w : Option Env}
      {hints : List Env} :
    (r : Request) → {a : Option (Answer r)} → {v : Verdict} →
    judge library ns s w hints r a = some v →
    ∃ m, request (families library) row (fun x => rule x = some (.bit true)) r = some m ∧
      Tells v.covered (Coverage m.feasible w) ∧ Tells v.coherent m.problem.coherent ∧
      ∀ b, a = some b → Tells v.valid (m.problem.valid b.means)
  | .one, a, _, h => by
    cases h
    refine ⟨_, rfl, e.covers w, e.any hints, ?_⟩
    rintro b rfl
    exact e.test b
  | .unique, a, _, h => by
    cases h
    refine ⟨_, rfl, e.covers w, e.single hints, ?_⟩
    rintro b rfl
    exact e.test b
  | .all, a, _, h => by
    cases h
    refine ⟨_, rfl, e.covers w, .some ⟨fun _ => rfl, fun _ => trivial⟩, ?_⟩
    rintro b rfl
    exact e.lists b hints
  | .count, a, _, h => by
    cases h
    refine ⟨_, rfl, e.covers w, .some ⟨fun _ => rfl, fun _ => trivial⟩, ?_⟩
    rintro b rfl
    exact e.count b hints
  | .classify, a, _, h => by
    cases h
    refine ⟨_, rfl, e.covers w, .some ⟨fun _ => rfl, fun _ => trivial⟩, ?_⟩
    rintro b rfl
    exact e.shape b hints
  | .min d, a, _, h => by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨f, hc, right⟩ := price_correct hc
    refine ⟨_, by rw [request, hc]; rfl, ?_⟩
    have := optimum_correct e right true (w := w) (hints := hints) (a := a)
      (fun q => Ask.optimize q fun x => (f x).getD []) (fun _ => Iff.rfl) (fun q x => Iff.rfl)
      (fun d => least_exists d _)
    simp only [and_assoc] at this
    exact this
  | .max d, a, _, h => by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨f, hc, right⟩ := price_correct hc
    refine ⟨_, by rw [request, hc]; rfl, ?_⟩
    have := optimum_correct e right false (w := w) (hints := hints) (a := a)
      (fun q => Ask.greatest q fun x => (f x).getD []) (fun _ => Iff.rfl)
      (fun q x => Ask.greatest_iff _ _ _) (fun d => greatest_exists d _)
    simp only [and_assoc] at this
    exact this
  | .prove d, a, _, h => by
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨f, hf, right⟩ := run_right d hl
    have ok : Tells (s.without (l.other (mentions d)) hints)
        (∀ x, (row x ∧ rule x = some (.bit true)) → f x = some (.bit true)) :=
      (e.without (Piece.Right.other (p := ⟨mentions d, l⟩) ⟨right, fun _ _ => term_agree d hf⟩)
        hints).congr (forall_congr' fun x => imp_congr_right fun _ => Classical.not_not.symm)
    refine ⟨_, by rw [request, hf]; rfl, ?_⟩
    split
    · next b hb =>
      refine ⟨e.covers w, .some (ok b hb), ?_⟩
      rintro _ rfl
      exact .some (ok b hb)
    · exact ⟨e.covers w, .none, fun _ _ => .none⟩

theorem readable_correct {samples : List Env} {c : Data} (h : readable library samples c = true) :
    Readable (families library) c := by
  unfold readable at h
  unfold Readable
  split at h
  · dsimp only
    split at h
    · next fs e =>
      rw [e]
      obtain ⟨r, -, h⟩ := List.any_eq_true.mp h
      obtain ⟨num, h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ds, hd, h⟩ := Option.any_eq_true _ _ |>.mp h
      obtain ⟨q, hq, h⟩ := Option.any_eq_true _ _ |>.mp h
      exact ⟨r, ds, q, num, hd, hq, h⟩
    · next e =>
      rw [e]
      rcases Bool.or_eq_true _ _ |>.mp h with h | h
      · exact .inl (List.isEmpty_iff.mp h)
      · obtain ⟨f, hf, h⟩ := Option.any_eq_true _ _ |>.mp h
        obtain ⟨r, -, h⟩ := List.any_eq_true.mp h
        have h := Bool.and_eq_true_iff.mp h
        exact .inr ⟨f.toFamily, r, by rw [family_solver, hf]; rfl, h.1, by rw [f.exact]; exact h.2⟩
  · contradiction

theorem entries_names : (ds : Fields) → (entries ds).map Entry.name = Fields.names ds
  | .nil => rfl
  | .cons _ _ ds => by rw [entries, List.map_cons, entries_names ds, Fields.names]

theorem declared_nodup {ds : Fields} {rule : Data} {a : Request} (h : declared ds rule a = true) :
    (Fields.names ds).Nodup := by
  unfold declared at h
  split at h
  · next s hs =>
    unfold Scope.open at hs
    dsimp only at hs
    split at hs
    · next new =>
      rw [entries_names, Scope.new, Bool.and_eq_true] at new
      exact distinct_nodup new.1
    · contradiction
  · contradiction

/-- Everything that `check` settles is true of the meaning of the question. -/
theorem check_correct {samples : List Env} {q : Statement} {w : Option Env}
    {a : Option (Answer q.request)} {hints : List Env} {v : Verdict}
    (h : check library samples q w a hints = some v) :
    ∃ m, meaning (families library) q = some m ∧ Tells v.covered (Coverage m.feasible w) ∧
      Tells v.coherent m.problem.coherent ∧
      ∀ b, a = some b → Tells v.valid (m.problem.valid b.means) := by
  unfold check at h
  unfold meaning
  split at h
  · next ds hs =>
    split at h
    · next ok =>
      rw [Bool.and_eq_true, List.all_eq_true] at ok
      simp only [hs]
      rw [ite_eq_left ⟨ok.1, fun c hc => readable_correct (ok.2 c hc)⟩]
      obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
      have nd := declared_nodup ok.1
      obtain ⟨row, f, hrow, hf, e⟩ := space_correct hs nd
      rw [hrow, Option.bind_some, hf, Option.bind_some]
      exact judge_correct e _ h
    · contradiction
  · contradiction

end Problema.General
