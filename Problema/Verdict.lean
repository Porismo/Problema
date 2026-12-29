import Problema.Compute
/-!
Settle a whole question in one calculation. `check` tests rows, searches the domains if
they can be listed and compares what it finds with an answer. `check_correct` proves that
everything it settles is true of `meaning`. Domains without an end cannot be searched, but
rows in them can still be tested.
-/

namespace Problema.General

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

/-- An integer from one number up to another. -/
def between (a b : Option Value) (v : Value) : Bool :=
  match v, a.bind Value.rational, b.bind Value.rational with
  | .int i, some l, some h => decide (l ≤ i) && decide ((i : Rat) ≤ h)
  | _, _, _ => false

variable (library : List Solver)

/-- Whether a value is in a domain, which can be infinite. -/
def admits : Data → Option (Env → Value → Bool)
  | .word w =>
    if w = w!"integer" then some fun _ v => match v with | .int _ => true | _ => false
    else if w = w!"rational" then
      some fun _ v => match v with | .int _ => true | .ratio q => !(Nat.beq q.den 1) | _ => false
    else none
  | .list xs => (runs library xs).map fun fs r v => fs.any fun f => decide (f r = some v)
  | .object (.cons n (.list xs) .nil) =>
    if n = w!"range" then
      (runs library xs).bind fun
      | [a, b] => some fun r v => between (a r) (b r) v
      | _ => none
    else if n = w!"from" then
      (supply library xs).bind fun (f, ys) =>
        (results f.run ys).map fun vs r v => decide (v ∈ (vs r).getD [])
    else none
  | _ => none

/-- Whether a row gives every name, in order, a value in its domain. -/
def fits : Fields → Option (Env → Env → Bool)
  | .nil => some fun _ x => x.isEmpty
  | .cons n d ds => (admits library d).bind fun d => (fits ds).map fun row r x =>
    match x with
    | (m, v) :: y => Nat.beq m n && d r v && row r y
    | [] => false

/-! ### Solutions

`hints` are rows that settle something without a search. They count only if each of them
is what it has to be: a certificate shows them to its reader. -/

/-- A test for solutions, and all of them if they can be listed. The names in a listed row
can have another order. -/
structure Space where
  test : Env → Bool
  found : Option (List Env)

def space (ds : Fields) (rule : Data) : Option Space :=
  (fits library ds).bind fun row => (run library rule).map fun f => {
    test := fun x => row x x && yes (f x)
    found := (choices library ds).bind fun cs =>
      (search cs ((split library rule).getD [⟨mentions rule, f⟩])).map fun find => find [] }

namespace Space
variable (s : Space)

/-- The solutions at which `c` has a value. -/
def only {α : Type} (c : Env → Option α) : Space where
  test x := s.test x && (c x).isSome
  found := s.found.map fun ys => ys.filter fun y => (c y).isSome

/-- The witness is a solution. Without a witness: there is no solution. -/
def covers : Option Env → Option Bool
  | some w => some (s.test w)
  | none => s.found.map List.isEmpty

/-- There is a solution, such as the one in `hints`. -/
def any : List Env → Option Bool
  | [] => s.found.map fun ys => !ys.isEmpty
  | [x] => if s.test x then some true else none
  | _ => none

/-- Two different solutions. -/
def two (x y : Env) : Bool := s.test x && s.test y && decide (x ≠ y)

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
  | [x] => if s.test x != decide (x ∈ xs) then some false else none
  | _ => none

/-- There are exactly this many solutions. Rows in `hints` are of no use here. -/
def count (n : Option Nat) : List Env → Option Bool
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

/-- `x` is a solution, and no other solution has a better cost. A row in `hints` with a
better cost refutes it. -/
def best (le : List Rat → List Rat → Bool) (c : Env → Option (List Rat)) (hints : List Env)
    (x : Env) : Option Bool :=
  match c x with
  | none => some false
  | some v =>
    let fine (y : Env) := match c y with | some w => le v w | none => true
    if !s.test x then some false else
    match hints with
    | [] => s.found.map fun ys => ys.all fine
    | [y] => if s.test y && !fine y then some false else none
    | _ => none

/-- The claim is true at every solution. A solution in `hints` at which it is not refutes it. -/
def always (f : Fun) : List Env → Option Bool
  | [] => s.found.map fun ys => ys.all fun y => yes (f y)
  | [x] => if s.test x && !yes (f x) then some false else none
  | _ => none

end Space

/-- The numbers in `["tuple", a, b]`, or the only one. -/
def price (d : Data) : Option (Env → Option (List Rat)) :=
  let numbers (fs : List Fun) (r : Env) := (values fs r).bind fun vs => vs.mapM Value.rational
  match d with
  | e!["tuple" | xs] => (runs library xs).map numbers
  | d => (run library d).map fun f => numbers [f]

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
def optimum (s : Space) (le : List Rat → List Rat → Bool) (c : Env → Option (List Rat))
    (w : Option Env) (hints : List Env) (a : Option Env) : Verdict :=
  match a.bind (s.best le c hints) with
  | some true => ⟨(s.only c).covers w, some true, some true⟩
  | v => ⟨(s.only c).covers w, (s.only c).any [], v⟩

def judge (ns : List Nat) (s : Space) (w : Option Env) (hints : List Env) :
    (a : Request) → Option (Answer a) → Option Verdict
  | .one, a => some ⟨s.covers w, s.any hints, a.map s.test⟩
  | .unique, a => some ⟨s.covers w, s.single hints, a.map s.test⟩
  | .all, a => some ⟨s.covers w, some true, a.bind fun xs => s.lists ns xs hints⟩
  | .count, a => some ⟨s.covers w, some true, a.bind fun n => s.count n hints⟩
  | .classify, a => some ⟨s.covers w, some true, a.bind fun t => s.shape t hints⟩
  | .min c, a => (price library c).map fun c => optimum s (fun v w => decide (v ≤ w)) c w hints a
  | .max c, a => (price library c).map fun c => optimum s (fun v w => decide (w ≤ v)) c w hints a
  | .prove c, a => (run library c).map fun f =>
    match s.always f hints with
    | some b => ⟨s.covers w, some b, a.map fun _ => b⟩
    | none => ⟨s.covers w, none, none⟩

/-- A family can read its arguments with the numbers in one of the `samples`. -/
def readable (samples : List Env) : Data → Bool
  | .list (.cons (.word w) xs) =>
    (mentioned xs).isEmpty || (solver library w).any fun f =>
      samples.any fun r => numeric r && ((fills r xs).bind f.run).isSome
  | _ => false

/-- Settle a question: test the witness, find out whether there is an answer and check the
given one. For each family with names in its arguments, `samples` has a row that makes them
readable. -/
def check (samples : List Env) (q : Statement) (w : Option Env) (a : Option (Answer q.request))
    (hints : List Env) : Option Verdict :=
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

theorem between_iff {a b : Option Value} {v : Value} : between a b v = true ↔ Between a b v := by
  unfold between Between
  split
  · next i l h ha hb =>
    rw [ha, hb, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · rintro ⟨k, m⟩; exact ⟨i, l, h, rfl, rfl, rfl, k, m⟩
    · rintro ⟨_, _, _, ⟨⟩, ⟨⟩, ⟨⟩, k, m⟩; exact ⟨k, m⟩
  · next no =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨i, l, h, rfl, ha, hb, -⟩
    exact no i l h rfl ha hb

variable {library : List Solver}

theorem admits_correct : (d : Data) → {t : Env → Value → Bool} → admits library d = some t →
    ∃ D, domain (families library) d = some D ∧ ∀ r v, D r v ↔ t r v = true
  | .word w, _, h => by
    rw [admits] at h
    rw [domain]
    split at h
    · next hw =>
      cases h
      rw [ite_eq_left hw]
      refine ⟨_, rfl, fun _ v => ?_⟩
      cases v <;> simp
    · next hw =>
      rw [ite_eq_right hw]
      split at h
      · next hw =>
        cases h
        rw [ite_eq_left hw]
        refine ⟨_, rfl, fun _ v => ?_⟩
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
        | bit b =>
          simp only [Bool.false_eq_true, iff_false]
          rintro ⟨p, hp⟩; unfold Value.number at hp; split at hp <;> cases hp
        | word w =>
          simp only [Bool.false_eq_true, iff_false]
          rintro ⟨p, hp⟩; unfold Value.number at hp; split at hp <;> cases hp
      · contradiction
  | .list xs, _, h => by
    rw [admits] at h
    obtain ⟨fs, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨_, by rw [domain, runs_correct xs hf]; rfl, fun r v => ?_⟩
    simp [List.any_eq_true]
  | .object (.cons n (.list xs) .nil), _, h => by
    rw [admits] at h
    rw [domain]
    split at h
    · next hn =>
      rw [ite_eq_left hn]
      obtain ⟨fs, hf, h⟩ := Option.bind_eq_some_iff.mp h
      rw [runs_correct xs hf]
      split at h
      · cases h; exact ⟨_, rfl, fun r v => between_iff.symm⟩
      · contradiction
    · next hn =>
      rw [ite_eq_right hn]
      split at h
      · next hm =>
        rw [ite_eq_left hm]
        obtain ⟨⟨F, ys⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨vs, hv, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [source_supply hs]
        refine ⟨_, by rw [Option.bind_some]; dsimp only; rw [F.exact, hv]; rfl, fun r v => ?_⟩
        cases e : vs r <;> simp [e]
      · contradiction
  | .int _, _, h => by simp [admits] at h
  | .bool _, _, h => by simp [admits] at h
  | .object .nil, _, h => by simp [admits] at h
  | .object (.cons _ (.word _) _), _, h => by simp [admits] at h
  | .object (.cons _ (.int _) _), _, h => by simp [admits] at h
  | .object (.cons _ (.bool _) _), _, h => by simp [admits] at h
  | .object (.cons _ (.object _) _), _, h => by simp [admits] at h
  | .object (.cons _ (.list _) (.cons _ _ _)), _, h => by simp [admits] at h

theorem fits_correct : (ds : Fields) → {t : Env → Env → Bool} → fits library ds = some t →
    ∃ row, frame (families library) ds = some row ∧ ∀ r x, row r x ↔ t r x = true
  | .nil, _, h => by
    rw [fits] at h
    cases h
    exact ⟨_, by rw [frame], fun _ x => by simp⟩
  | .cons n d ds, _, h => by
    rw [fits] at h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨D, hD, same⟩ := admits_correct d ht
    obtain ⟨row, hrow, rest⟩ := fits_correct ds hu
    refine ⟨_, by rw [frame, hD, hrow]; rfl, fun r x => ?_⟩
    cases x with
    | nil => simp
    | cons p y =>
      obtain ⟨m, v⟩ := p
      simp only [Bool.and_eq_true, Nat.beq_eq, ← same, ← rest]
      constructor
      · rintro ⟨_, _, ⟨⟩, a, b⟩; exact ⟨⟨rfl, a⟩, b⟩
      · rintro ⟨⟨rfl, a⟩, b⟩; exact ⟨_, _, rfl, a, b⟩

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

/-- The test and the search are right about the solutions `p`. -/
structure Exact (s : Space) (ns : List Nat) (p : Env → Prop) : Prop where
  test : ∀ x, s.test x = true ↔ p x
  found : ∀ ys, s.found = some ys → Listed ns p [] ys

variable {s : Space} {ns : List Nat} {p : Env → Prop}

theorem Exact.only {α : Type} {c : Env → Option α} (e : s.Exact ns p)
    (hc : ∀ a b : Env, (∀ n, a.lookup n = b.lookup n) → c a = c b) :
    (s.only c).Exact ns fun x => p x ∧ (c x).isSome := by
  refine ⟨fun x => by simp only [Space.only, Bool.and_eq_true, e.test], fun zs h => ?_⟩
  obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  have l := e.found ys hy
  refine ⟨l.once.sublist (List.filter_sublist.map _), fun x => ?_, fun y m => l.same y
    (List.mem_filter.mp m).1⟩
  rw [← l.mem]
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨y, ⟨m, k⟩, rfl⟩; exact ⟨⟨y, m, rfl⟩, by rwa [l.entry hc m]⟩
  · rintro ⟨⟨y, m, rfl⟩, k⟩; exact ⟨y, ⟨m, by rwa [l.entry hc m] at k⟩, rfl⟩

theorem Exact.covers (e : s.Exact ns p) (w : Option Env) : Tells (s.covers w) (Coverage p w) := by
  cases w with
  | some w => exact .some (e.test w).symm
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
    · next h => exact .some ⟨fun _ => rfl, fun _ => ⟨x, (e.test x).mp h⟩⟩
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
      simp only [two, Bool.and_eq_true, decide_eq_true_iff, e.test] at h
      refine .some ⟨fun ⟨z, _, only⟩ => absurd ((only x h.1.1).trans (only y h.1.2).symm) h.2,
        nofun⟩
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
    split
    · next hx =>
      refine .some ⟨fun all => ?_, nofun⟩
      have : s.test x = decide (x ∈ xs) := by
        rw [Bool.eq_iff_iff, decide_eq_true_iff, e.test]; exact (all x).symm
      simp [this] at hx
    · exact .none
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

/-- The relation between two costs that `le` decides, at solutions that have a cost. -/
theorem Exact.best (e : s.Exact ns p) {le : List Rat → List Rat → Bool}
    {c : Env → Option (List Rat)}
    (hc : ∀ a b : Env, (∀ n, a.lookup n = b.lookup n) → c a = c b) (hints : List Env) (x : Env) :
    Tells (s.best le c hints x) ((p x ∧ (c x).isSome) ∧ ∀ y, p y ∧ (c y).isSome →
      le ((c x).getD []) ((c y).getD []) = true) := by
  unfold Space.best
  split
  · next h => exact .some (by simp [h])
  · next v h =>
    have fine : ∀ y, (match c y with | some w => le v w | none => true) = true ↔
        ((c y).isSome → le v ((c y).getD []) = true) := by
      intro y; cases c y <;> simp
    dsimp only
    split
    · next bad =>
      rw [Bool.not_eq_true', ← Bool.not_eq_true, e.test] at bad
      exact .some ⟨fun ⟨ok, _⟩ => absurd ok.1 bad, nofun⟩
    · next good =>
      rw [Bool.not_eq_true', Bool.not_eq_false, e.test] at good
      split
      · intro b hb
        obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp hb
        have l := e.found ys hy
        rw [List.all_eq_true]
        simp only [fine, h, Option.isSome_some, and_true, good, true_and, Option.getD_some]
        constructor
        · intro all y m k
          have := l.entry hc m
          have := all (arrange ns y) ⟨(l.mem _).mp (List.mem_map_of_mem m), by rwa [this]⟩
          rwa [l.entry hc m] at this
        · rintro all x ⟨hx, k⟩
          obtain ⟨y, m, rfl⟩ := List.mem_map.mp ((l.mem x).mpr hx)
          rw [l.entry hc m] at k ⊢
          exact all y m k
      · next y =>
        split
        · next hy =>
          rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, fine, e.test] at hy
          exact .some ⟨fun ⟨_, all⟩ =>
            absurd (fun k => by have := all y ⟨hy.1, k⟩; rwa [h] at this) hy.2, nofun⟩
        · exact .none
      · exact .none

theorem Exact.always (e : s.Exact ns p) (hints : List Env) {f : Fun}
    (hf : ∀ a b : Env, (∀ n, a.lookup n = b.lookup n) → f a = f b) :
    Tells (s.always f hints) (∀ x, p x → f x = some (.bit true)) := by
  unfold Space.always
  split
  · intro b hb
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp hb
    have l := e.found ys hy
    rw [List.all_eq_true]
    simp only [yes_iff]
    constructor
    · intro all y m
      have := all _ ((l.mem _).mp (List.mem_map_of_mem m))
      rwa [l.entry hf m] at this
    · intro all x hx
      obtain ⟨y, m, rfl⟩ := List.mem_map.mp ((l.mem x).mpr hx)
      rw [l.entry hf m]
      exact all y m
  · next x =>
    split
    · next hx =>
      rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, yes_iff, e.test] at hx
      exact .some ⟨fun all => absurd (all x hx.1) hx.2, nofun⟩
    · exact .none
  · exact .none

end Space

theorem space_correct {ds : Fields} {rule : Data} {s : Space} (h : space library ds rule = some s)
    (nd : (Fields.names ds).Nodup) : ∃ row f, frame (families library) ds = some row ∧
      term (families library) rule = some f ∧
      s.Exact (Fields.names ds) fun x => row x x ∧ f x = some (.bit true) := by
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨row, hrow, same⟩ := fits_correct ds ht
  refine ⟨row, f, hrow, run_correct rule hf, fun x => ?_, fun ys hy => ?_⟩
  · rw [Bool.and_eq_true, yes_iff, same]
  · obtain ⟨cs, hc, hy⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨find, hs, rfl⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨row', hrow', rows, sound, names⟩ := choices_correct ds hc
    cases hrow.symm.trans hrow'
    have parts := split_correct rule hf
    have := search_listed hs sound parts.1 (names ▸ nd) []
    rw [names] at this
    simpa only [List.append_nil, ← rows, ← parts.2] using this

theorem price_correct {d : Data} {c : Env → Option (List Rat)} (h : price library d = some c) :
    cost (families library) d = some c ∧ ∀ a b : Env, (∀ n, a.lookup n = b.lookup n) → c a = c b := by
  unfold price at h
  unfold cost
  have same {fs : List Fun} (hf : ∀ f ∈ fs, ∀ a b : Env, (∀ n, a.lookup n = b.lookup n) → f a = f b)
      (a b : Env) (e : ∀ n, a.lookup n = b.lookup n) :
      ((values fs a).bind fun vs => vs.mapM Value.rational) =
        (values fs b).bind fun vs => vs.mapM Value.rational := by
    rw [values_agree fs fun f m => hf f m a b e]
  split at h
  · next xs =>
    obtain ⟨fs, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    have hf := runs_correct xs hf
    refine ⟨?_, same fun f m a b e => terms_agree xs hf (fun n _ => e n) f m⟩
    split
    · next he => cases he; rw [hf]; rfl
    · next no => exact absurd rfl (no _)
  · next no =>
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    have hf := run_correct _ hf
    refine ⟨?_, same fun g m a b e => ?_⟩
    · split
      · exact absurd rfl (no _)
      · rw [hf]; rfl
    · cases List.mem_singleton.mp m
      exact term_agree _ hf fun n _ => e n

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
    {le : List Rat → List Rat → Bool} {c : Env → Option (List Rat)}
    (hc : ∀ a b : Env, (∀ n, a.lookup n = b.lookup n) → c a = c b) {w : Option Env}
    {hints : List Env} {a : Option Env} (P : (Env → Prop) → Problem Env)
    (hP : ∀ q, (P q).coherent ↔ ∃ x, (P q).valid x)
    (valid : ∀ q x, (P q).valid x ↔ q x ∧ ∀ y, q y → le ((c x).getD []) ((c y).getD []) = true)
    (exist : ∀ d : Domain Env, (∃ x, d.holds x) → (P d.holds).coherent) :
    let q := fun x => p x ∧ (c x).isSome
    Tells (optimum s le c w hints a).covered (Coverage q w) ∧
      Tells (optimum s le c w hints a).coherent (P q).coherent ∧
      ∀ x, a = some x → Tells (optimum s le c w hints a).valid ((P q).valid x) := by
  intro q
  have only := e.only hc
  have right (x : Env) : Tells (s.best le c hints x) ((P q).valid x) :=
    (e.best hc hints x).congr (valid q x)
  unfold optimum
  split
  · next h =>
    obtain ⟨x, rfl, hx⟩ := Option.bind_eq_some_iff.mp h
    have ok := (right x _ hx).mpr rfl
    refine ⟨only.covers w, .some ⟨fun _ => rfl, fun _ => (hP q).mpr ⟨x, ok⟩⟩, ?_⟩
    rintro _ ⟨⟩
    exact .some ⟨fun _ => rfl, fun _ => ok⟩
  · refine ⟨only.covers w, fun b hb => ?_, fun x hx => ?_⟩
    · refine Iff.trans ?_ (only.any [] b hb)
      refine ⟨fun h => ((hP q).mp h).elim fun x hx => ⟨x, ((valid q x).mp hx).1⟩, fun h => ?_⟩
      obtain ⟨ys, hy, -⟩ := Option.map_eq_some_iff.mp hb
      exact exist (only.found ys hy).domain h
    · subst hx; exact right x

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
    exact .some (e.test b).symm
  | .unique, a, _, h => by
    cases h
    refine ⟨_, rfl, e.covers w, e.single hints, ?_⟩
    rintro b rfl
    exact .some (e.test b).symm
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
    obtain ⟨hc, same⟩ := price_correct hc
    refine ⟨_, by rw [request, hc]; rfl, ?_⟩
    have := optimum_correct e (le := fun v w => decide (v ≤ w)) same (w := w) (hints := hints)
      (a := a)
      (fun q => Ask.optimize q fun x => (c x).getD []) (fun _ => Iff.rfl)
      (fun q x => and_congr_right fun _ => forall_congr' fun y => imp_congr_right fun _ =>
        decide_eq_true_iff.symm) (fun d => least_exists d _)
    simp only [and_assoc] at this
    exact this
  | .max d, a, _, h => by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hc, same⟩ := price_correct hc
    refine ⟨_, by rw [request, hc]; rfl, ?_⟩
    have := optimum_correct e (le := fun v w => decide (w ≤ v)) same (w := w) (hints := hints)
      (a := a)
      (fun q => Ask.greatest q fun x => (c x).getD []) (fun _ => Iff.rfl)
      (fun q x => (Ask.greatest_iff _ _ _).trans <| and_congr_right fun _ => forall_congr' fun y =>
        imp_congr_right fun _ => decide_eq_true_iff.symm) (fun d => greatest_exists d _)
    simp only [and_assoc] at this
    exact this
  | .prove d, a, _, h => by
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    have hf := run_correct d hf
    have ok := e.always hints fun a b k => term_agree d hf fun n _ => k n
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
  · rcases Bool.or_eq_true _ _ |>.mp h with h | h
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
