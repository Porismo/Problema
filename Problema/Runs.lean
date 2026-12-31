import Problema.Rationals
/-!
Processes with a reserve. A step leads from one node to another. It needs a reserve of at
least `take`, takes `take` away and then adds `give`. A run takes one step after another and
may choose any step that is possible. Is there a run that never ends, and from which reserve?

The definitions speak about infinite paths. The calculation keeps the best way that it knows
to every node. A walk that comes back to a node with at least as much as before can repeat
this circuit forever. If there is no such walk, then the best way to a node visits no node
twice. So it is short, and a few rounds through the steps find it.
-/

namespace Problema.Runs

/-- A step from `source` to `target`. It is possible with a reserve of at least `take`. It
    takes `take` away and then adds `give`. -/
structure Step where
  source : Nat
  target : Nat
  take : Nat
  give : Nat

/-- A node and the reserve there. -/
abbrev State := Nat × Nat

/-- One of the steps leads from the state `x` to the state `y`. -/
def Next (steps : List Step) (x y : State) : Prop :=
  ∃ s ∈ steps, s.source = x.1 ∧ s.take ≤ x.2 ∧ y = (s.target, x.2 - s.take + s.give)

/-- Some run from the state `x` never ends. -/
def Endless (steps : List Step) (x : State) : Prop :=
  ∃ path : Nat → State, path 0 = x ∧ ∀ i, Next steps (path i) (path (i + 1))

/-- `n` is the least reserve from which some run from the node never ends. -/
def Least (steps : List Step) (node n : Nat) : Prop :=
  Endless steps (node, n) ∧ ∀ k, Endless steps (node, k) → n ≤ k

/-- A question about the runs from a node. -/
inductive Query where
  /-- Does some run from the node with this reserve never end? The result is 1 or 0. -/
  | endless (node : Nat) (reserve : Option Nat)
  /-- The least reserve from which some run from the node never ends. -/
  | least (node : Nat)

open scoped Classical in
/-- A query without an answer has the result `none`: the reserve is undefined, or every run
    from the node ends, whatever the reserve. -/
noncomputable def Query.read (steps : List Step) : Query → Option Rat
  | .endless node reserve => reserve.map fun n => if Endless steps (node, n) then 1 else 0
  | .least node => if h : ∃ n, Least steps node n then some (h.choose : Nat) else none

/-- The least reserve is undefined exactly if every run from the node ends, whatever the
    reserve. -/
theorem least_undefined (steps : List Step) (node : Nat) :
    (Query.least node).read steps = none ↔ ∀ n, ¬ Endless steps (node, n) := by
  have same : (Query.least node).read steps = none ↔ ¬ ∃ n, Least steps node n := by
    simp only [Query.read]
    split <;> simp_all
  rw [same]
  constructor
  · intro no n
    induction n using Nat.strongRecOn with
    | ind n below =>
      exact fun h => no ⟨n, h, fun k good => Nat.le_of_not_lt fun lt => below k lt good⟩
  · rintro no ⟨n, h, _⟩
    exact no n h

/-- An amount in a question. There are none below zero. -/
def amount : Int → Option Nat
  | .ofNat n => some n
  | .negSucc _ => none

/-- A step in a question. It is undefined if one of its amounts is below zero. -/
def step (source target : Nat) (take give : Int) : Option Step :=
  (amount take).bind fun take => (amount give).map fun give => ⟨source, target, take, give⟩

/-- One result for each query. All are undefined if one of the steps is. -/
noncomputable def reading (steps : List (Option Step)) (queries : List Query) :
    List (Option Rat) :=
  queries.map fun q => (steps.mapM id).bind fun steps => q.read steps

/-! ### The calculation -/

/-- Calculate `n`, then go on. The kernel would otherwise carry long sums along. -/
def settle {α : Type} (n : Nat) (go : Nat → α) : α :=
  match n with
  | 0 => go 0
  | n + 1 => go (n + 1)

/-- The value of the best known way to each node that has one. -/
abbrev Table := List (Nat × Nat)

/-- The value of the best known way to the node `q`. -/
def find (q : Nat) : Table → Option Nat
  | [] => none
  | (p, v) :: t => bif Nat.beq p q then some v else find q t

/-- Raise the value of the node `q` to `v`. The result is `none` if it is not below `v`. -/
def raise (q v : Nat) : Table → Option Table
  | [] => some [(q, v)]
  | (p, u) :: t =>
    bif Nat.beq p q then bif Nat.ble v u then none else some ((p, v) :: t)
    else match raise q v t with
      | none => none
      | some t => some ((p, u) :: t)

/-- Try every step once. The value `w * n + k` says that `k` steps lead to the reserve `n`.
    The amounts in the steps are in the same unit. A way with more than `m` steps has a
    circuit that can be repeated, and the result is `none`. Otherwise it is the new table, and
    whether it has changed. -/
def round (w m : Nat) : List Step → Bool → Table → Option (Bool × Table)
  | [], changed, t => some (changed, t)
  | s :: steps, changed, t =>
    match find s.source t with
    | none => round w m steps changed t
    | some v =>
      bif Nat.ble s.take v then
        settle (v - s.take + s.give) fun v =>
          match raise s.target v t with
          | none => round w m steps changed t
          | some t => bif Nat.ble (v % w) m then round w m steps true t else none
      else round w m steps changed t

/-- Repeat the round up to `n` times. The result is `false` if the table stays the same. -/
def grows (w m : Nat) (steps : List Step) : Nat → Table → Bool
  | 0, _ => true
  | n + 1, t =>
    match round w m steps false t with
    | none => true
    | some (true, t) => grows w m steps n t
    | some (false, _) => false

/-- What the calculation needs to know about the steps. -/
structure Plan where
  /-- How many nodes a step leaves. -/
  nodes : Nat
  /-- How many binary digits the least reserve can have. -/
  digits : Nat
  /-- The steps with amounts in the unit `nodes + 2`. Every step also adds one. -/
  steps : List Step

/-- The nodes that a step leaves, each of them once. -/
def sources : List Step → List Nat → List Nat
  | [], found => found
  | s :: steps, found =>
    bif found.any (Nat.beq s.source) then sources steps found
    else sources steps (s.source :: found)

/-- The greatest amount that a step takes. -/
def largest : List Step → Nat → Nat
  | [], n => n
  | s :: steps, n => bif Nat.ble s.take n then largest steps n else largest steps s.take

/-- Bring the amounts of all steps into the unit `w`, then go on. -/
def scale {α : Type} (w : Nat) : List Step → (List Step → α) → α
  | [], go => go []
  | s :: steps, go =>
    settle s.source fun source => settle s.target fun target =>
      settle (w * s.take) fun take => settle (w * s.give + 1) fun give =>
        scale w steps fun steps => go (⟨source, target, take, give⟩ :: steps)

/-- Prepare the steps for all queries, then go on. -/
def plan {α : Type} (steps : List Step) (go : Plan → α) : α :=
  settle (sources steps []).length fun nodes =>
    settle (Nat.log2 (nodes * largest steps 0) + 1) fun digits =>
      settle (nodes + 2) fun w => scale w steps fun steps => go ⟨nodes, digits, steps⟩

/-- Does some run from the node with this reserve never end? -/
def Plan.endless (p : Plan) (node reserve : Nat) : Bool :=
  settle (p.nodes + 2) fun w =>
    settle (w * reserve) fun v => grows w p.nodes p.steps (p.nodes + 1) [(node, v)]

/-- The least number from `base` on at which the test succeeds, if it succeeds at
    `base + 2 ^ digits - 1`. Each digit takes one test. -/
def search (test : Nat → Bool) : Nat → Nat → Nat
  | 0, base => base
  | digits + 1, base =>
    settle (base + 2 ^ digits) fun next =>
      bif test (next - 1) then search test digits base else search test digits next

/-- The result of one query. The largest number with `digits` digits is enough for `least`,
    or no reserve is. -/
def Query.eval (p : Plan) : Query → Option Nat
  | .endless node reserve => reserve.map fun n => bif p.endless node n then 1 else 0
  | .least node =>
    bif p.endless node (2 ^ p.digits - 1) then some (search (p.endless node) p.digits 0) else none

/-- The results one after another. Each of them is calculated only once. -/
def results (p : Plan) : List Query → List (Option Rat)
  | [] => []
  | q :: queries =>
    match q.eval p with
    | none => none :: results p queries
    | some n => settle n fun n => some (n : Rat) :: results p queries

/-- The results of all queries by calculation. -/
def solve (steps : List (Option Step)) (queries : List Query) : List (Option Rat) :=
  match steps.mapM id with
  | none => queries.map fun _ => none
  | some steps => plan steps fun p => results p queries

/-! ### Walks and circuits -/

variable {steps : List Step} {x y z : State} {w m k : Nat} {t u : Table}

/-- `k` steps lead from the state `x` to another state. -/
inductive Walk (steps : List Step) (x : State) : Nat → State → Prop
  | stay : Walk steps x 0 x
  | step {k : Nat} {y z : State} : Walk steps x k y → Next steps y z → Walk steps x (k + 1) z

theorem Walk.first {k : Nat} {z : State} (h : Walk steps x (k + 1) z) :
    ∃ y, Next steps x y ∧ Walk steps y k z := by
  induction k generalizing z with
  | zero =>
    cases h with
    | step before next => cases before; exact ⟨z, next, .stay⟩
  | succ k ih =>
    cases h with
    | step before next =>
      obtain ⟨y, first, rest⟩ := ih before
      exact ⟨y, first, rest.step next⟩

/-- The same state with `d` more. -/
def more (d : Nat) (x : State) : State := (x.1, x.2 + d)

theorem Next.more (d : Nat) (h : Next steps x y) : Next steps (more d x) (more d y) := by
  obtain ⟨s, mem, source, enough, rfl⟩ := h
  refine ⟨s, mem, source, Nat.le_add_right_of_le enough, ?_⟩
  simp only [Runs.more, Prod.mk.injEq, true_and]
  omega

theorem Walk.more (d : Nat) (h : Walk steps x k y) :
    Walk steps (more d x) k (more d y) := by
  induction h with
  | stay => exact .stay
  | step _ next ih => exact ih.step (next.more d)

theorem Endless.more (d : Nat) : Endless steps x → Endless steps (more d x)
  | ⟨path, start, next⟩ =>
    ⟨fun i => Runs.more d (path i), congrArg _ start, fun i => (next i).more d⟩

/-- A walk of at most `m` steps comes back to a node with at least as much as before. -/
def Loop (steps : List Step) (m : Nat) (x : State) : Prop :=
  ∃ i j y z, Walk steps x i y ∧ Walk steps y (j + 1) z ∧ z.1 = y.1 ∧ y.2 ≤ z.2 ∧ i + j + 1 ≤ m

/-- The circuit can be repeated forever. -/
theorem Loop.endless (h : Loop steps m x) : Endless steps x := by
  obtain ⟨i, j, y, z, before, circuit, back, enough, _⟩ := h
  let Good (s : State) := ∃ k d, Walk steps s k (more d y)
  have next (s : State) : Good s → ∃ t, Next steps s t ∧ Good t := by
    rintro ⟨_ | k, d, walk⟩
    · cases walk
      obtain ⟨t, first, rest⟩ := (circuit.more d).first
      have same : more d z = more (d + (z.2 - y.2)) y := by
        simp only [more, back, Prod.mk.injEq, true_and]
        omega
      exact ⟨t, first, j, _, same ▸ rest⟩
    · obtain ⟨t, first, rest⟩ := walk.first
      exact ⟨t, first, k, d, rest⟩
  let path : Nat → Subtype Good := Nat.rec ⟨x, i, 0, before⟩
    fun _ s => ⟨(next s s.2).choose, (next s s.2).choose_spec.2⟩
  exact ⟨fun i => (path i).1, rfl, fun i => (next _ (path i).2).choose_spec.1⟩

/-! ### The table -/

theorem settle_eq {α : Type} (n : Nat) (go : Nat → α) : settle n go = go n := by
  cases n <;> rfl

theorem raise_none {q v : Nat} (h : raise q v t = none) : ∃ u, find q t = some u ∧ v ≤ u := by
  induction t with
  | nil => simp [raise] at h
  | cons e t ih =>
    obtain ⟨p, u⟩ := e
    simp only [raise, find] at h ⊢
    cases same : Nat.beq p q with
    | true =>
      cases le : Nat.ble v u with
      | true => exact ⟨u, rfl, Nat.le_of_ble_eq_true le⟩
      | false => simp [same, le] at h
    | false =>
      cases r : raise q v t with
      | none => simpa using ih r
      | some t => simp [same, r] at h

theorem raise_some {q v : Nat} (h : raise q v t = some u) :
    (∀ n, find q t = some n → n < v) ∧
      ∀ p, find p u = if p = q then some v else find p t := by
  induction t generalizing u with
  | nil =>
    cases h
    refine ⟨fun _ h => by simp [find] at h, fun p => ?_⟩
    by_cases same : p = q
    · simp [find, same]
    · simp [find, same, Ne.symm same]
  | cons e t ih =>
    obtain ⟨p, n⟩ := e
    simp only [raise] at h
    cases same : Nat.beq p q with
    | true =>
      cases le : Nat.ble v n with
      | true => simp [same, le] at h
      | false =>
        simp only [same, le, Bool.cond_true, Bool.cond_false, Option.some.injEq] at h
        subst h
        cases Nat.eq_of_beq_eq_true same
        refine ⟨fun k h => ?_, fun r => ?_⟩
        · simp only [find, same, Bool.cond_true, Option.some.injEq] at h
          subst h
          exact Nat.lt_of_not_le fun h => by simp [Nat.ble_eq_true_of_le h] at le
        · by_cases other : r = q
          · simp [find, other]
          · simp [find, other, Ne.symm other]
    | false =>
      cases r : raise q v t with
      | none => simp [same, r] at h
      | some u =>
        simp only [same, r, Bool.cond_false, Option.some.injEq] at h
        subst h
        obtain ⟨less, found⟩ := ih r
        refine ⟨by simpa [find, same] using less, fun r => ?_⟩
        have ne : p ≠ q := Nat.ne_of_beq_eq_false same
        by_cases other : r = p
        · simp [find, other, ne]
        · simp [find, found, Ne.symm other]

/-- The table has a way to the node of `x` that is at least as good as `k` steps to `x`. -/
def Known (w : Nat) (t : Table) (k : Nat) (x : State) : Prop :=
  ∃ v, find x.1 t = some v ∧ w * x.2 + k ≤ v

/-- The table `u` has a way to every node to which `t` has one, and it is as good. -/
def Extends (t u : Table) : Prop :=
  ∀ q v, find q t = some v → ∃ n, find q u = some n ∧ v ≤ n

theorem Extends.refl (t : Table) : Extends t t := fun _ v h => ⟨v, h, Nat.le_refl v⟩

theorem Extends.trans {t u r : Table} (h : Extends t u) (g : Extends u r) : Extends t r := by
  intro q v found
  obtain ⟨n, found, le⟩ := h q v found
  obtain ⟨k, found, more⟩ := g q n found
  exact ⟨k, found, Nat.le_trans le more⟩

theorem Known.mono (e : Extends t u) (h : Known w t k x) : Known w u k x := by
  obtain ⟨v, found, le⟩ := h
  obtain ⟨n, found, more⟩ := e _ _ found
  exact ⟨n, found, Nat.le_trans le more⟩

theorem raise_extends {q v : Nat} (h : raise q v t = some u) : Extends t u := by
  obtain ⟨less, found⟩ := raise_some h
  intro p n old
  rw [found]
  by_cases same : p = q
  · subst same
    exact ⟨v, by simp, Nat.le_of_lt (less n old)⟩
  · exact ⟨n, by simp [same, old], Nat.le_refl n⟩

/-! ### One round -/

/-- A step with its amounts in the unit `w`. -/
def Step.scale (w : Nat) (s : Step) : Step := ⟨s.source, s.target, w * s.take, w * s.give + 1⟩

/-- What a step does to the value of a way. -/
theorem value {take give n : Nat} (le : take ≤ n) :
    w * n + k - w * take + (w * give + 1) = w * (n - take + give) + (k + 1) := by
  obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_of_le le
  simp only [Nat.add_sub_cancel_left, Nat.mul_add]
  omega

/-- What a round with the steps `part` does to the table `t`. The result is `u`. -/
structure Improved (w : Nat) (part : List Step) (c d : Bool) (t u : Table) : Prop where
  /-- No way is lost. -/
  grow : Extends t u
  /-- Every way in `t` is continued by every step. -/
  ways : ∀ s ∈ part, ∀ x k, s.source = x.1 → s.take ≤ x.2 → Known w t k x →
    Known w u (k + 1) (s.target, x.2 - s.take + s.give)
  /-- The table is the same, or a value has grown. -/
  same : d = false → c = false ∧ u = t
  changed : d = true → c = true ∨ ∃ q v, find q u = some v ∧ ∀ n, find q t = some n → n < v

theorem Improved.skip {s : Step} {part : List Step} {c d : Bool}
    (none : ∀ x k, s.source = x.1 → s.take ≤ x.2 → Known w t k x →
      Known w t (k + 1) (s.target, x.2 - s.take + s.give))
    (h : Improved w part c d t u) : Improved w (s :: part) c d t u where
  grow := h.grow
  ways := List.forall_mem_cons.mpr ⟨fun x k a b c => (none x k a b c).mono h.grow, h.ways⟩
  same := h.same
  changed := h.changed

theorem round_improves (part : List Step) {c d : Bool}
    (h : round w m (part.map (Step.scale w)) c t = some (d, u)) : Improved w part c d t u := by
  induction part generalizing c t with
  | nil =>
    cases h
    exact ⟨.refl _, by simp, fun h => ⟨h, rfl⟩, .inl⟩
  | cons s part ih =>
    simp only [List.map_cons, round, Step.scale, settle_eq] at h
    split at h
    · next none =>
      refine (ih h).skip fun x k a _ ⟨v, found, _⟩ => ?_
      rw [← a, none] at found
      contradiction
    · next v found =>
      cases enough : Nat.ble (w * s.take) v with
      | false =>
        rw [enough] at h
        refine (ih h).skip fun x k a b ⟨n, known, le⟩ => ?_
        rw [← a, found] at known
        cases known
        have := Nat.mul_le_mul_left w b
        exact absurd (Nat.ble_eq_true_of_le (show w * s.take ≤ v by omega)) (by simp [enough])
      | true =>
        rw [enough, Bool.cond_true] at h
        -- A way to the source is worth at most `v`, so this is the most that the step can give.
        have reach (x : State) (k : Nat) (a : s.source = x.1) (b : s.take ≤ x.2)
            (known : Known w t k x) :
            w * (x.2 - s.take + s.give) + (k + 1) ≤ v - w * s.take + (w * s.give + 1) := by
          obtain ⟨n, known, le⟩ := known
          rw [← a, found] at known
          cases known
          have := value (w := w) (k := k) (give := s.give) b
          omega
        split at h
        · next r =>
          obtain ⟨n, known, le⟩ := raise_none r
          exact (ih h).skip fun x k a b c => ⟨n, known, Nat.le_trans (reach x k a b c) le⟩
        · next r raised =>
          cases short : Nat.ble ((v - w * s.take + (w * s.give + 1)) % w) m with
          | false => simp [short] at h
          | true =>
            rw [short, Bool.cond_true] at h
            obtain ⟨less, values⟩ := raise_some raised
            have grow := raise_extends raised
            have rest := ih h
            refine ⟨grow.trans rest.grow, List.forall_mem_cons.mpr ⟨fun x k a b c => ?_, ?_⟩,
              fun h => ?_, fun _ => .inr ?_⟩
            · exact Known.mono rest.grow ⟨_, by simp [values], reach x k a b c⟩
            · exact fun s mem x k a b c => rest.ways s mem x k a b (c.mono grow)
            · exact Bool.noConfusion (rest.same h).1
            · obtain ⟨n, found, le⟩ := rest.grow s.target _ (by rw [values]; exact ite_eq_left rfl)
              exact ⟨_, n, found, fun k old => Nat.lt_of_lt_of_le (less k old) le⟩

/-! ### If the table stays the same, then every run ends -/

theorem bounded (t : Table) : ∃ b, ∀ q v, find q t = some v → v ≤ b := by
  induction t with
  | nil => exact ⟨0, fun _ _ h => by simp [find] at h⟩
  | cons e t ih =>
    obtain ⟨b, le⟩ := ih
    refine ⟨max e.2 b, fun q v h => ?_⟩
    simp only [find] at h
    cases same : Nat.beq e.1 q with
    | true => simp only [same, Bool.cond_true, Option.some.injEq] at h; omega
    | false => simp only [same, Bool.cond_false] at h; have := le q v h; omega

theorem stable (known : Known w t 0 x)
    (ways : ∀ y z k, Next steps y z → Known w t k y → Known w t (k + 1) z) : ¬ Endless steps x := by
  rintro ⟨path, rfl, next⟩
  have all (i : Nat) : Known w t i (path i) := by
    induction i with
    | zero => exact known
    | succ i ih => exact ways _ _ _ (next i) ih
  obtain ⟨b, bound⟩ := bounded t
  obtain ⟨v, found, le⟩ := all (b + 1)
  have := bound _ _ found
  omega

theorem Improved.next {c d : Bool} (h : Improved w steps c d t u) {y z : State} {k : Nat} :
    Next steps y z → Known w t k y → Known w u (k + 1) z := by
  rintro ⟨s, mem, source, enough, rfl⟩ known
  exact h.ways s mem y k source enough known

theorem grows_false {n : Nat} (known : Known w t 0 x)
    (h : grows w m (steps.map (Step.scale w)) n t = false) : ¬ Endless steps x := by
  induction n generalizing t with
  | zero => simp [grows] at h
  | succ n ih =>
    rw [grows] at h
    split at h
    · contradiction
    · next r => exact ih (known.mono (round_improves _ r).grow) h
    · next u r =>
      have done := round_improves _ r
      obtain rfl := (done.same rfl).2
      exact stable known fun _ _ _ => done.next

/-! ### If no walk can repeat a circuit, then the table stays the same -/

/-- A walk from `x` to a state, with the states before it, the last one first. The table `t`
    has a way to each of these states that is at least as good. -/
inductive Trail (steps : List Step) (w : Nat) (t : Table) (x : State) : List State → State → Prop
  | stay : Known w t 0 x → Trail steps w t x [] x
  | step {before : List State} {y z : State} : Trail steps w t x before y → Next steps y z →
      Known w t (before.length + 1) z → Trail steps w t x (y :: before) z

variable {before : List State}

theorem Trail.mono (grow : Extends t u) (h : Trail steps w t x before y) :
    Trail steps w u x before y := by
  induction h with
  | stay known => exact .stay (known.mono grow)
  | step _ next known ih => exact .step ih next (known.mono grow)

theorem Trail.walk (h : Trail steps w t x before y) :
    Walk steps x before.length y ∧ Known w t before.length y := by
  induction h with
  | stay known => exact ⟨.stay, known⟩
  | step _ next known ih => exact ⟨ih.1.step next, known⟩

/-- The walk up to one of the states before the last, and the rest of it. -/
theorem Trail.split (h : Trail steps w t x before z) : ∀ y ∈ before, ∃ i j,
    Walk steps x i y ∧ Walk steps y (j + 1) z ∧ i + j + 1 = before.length ∧ Known w t i y := by
  induction h with
  | stay => simp
  | @step before y z trail next _ ih =>
    refine List.forall_mem_cons.mpr
      ⟨⟨before.length, 0, trail.walk.1, .step .stay next, rfl, trail.walk.2⟩, fun u mem => ?_⟩
    obtain ⟨i, j, first, rest, length, known⟩ := ih u mem
    exact ⟨i, j + 1, first, rest.step next, by simp only [List.length_cons]; omega, known⟩

theorem Trail.leaves (h : Trail steps w t x before y) :
    ∀ q ∈ before.map Prod.fst, ∃ s ∈ steps, s.source = q := by
  induction h with
  | stay => simp
  | step _ next _ ih =>
    obtain ⟨s, mem, source, _⟩ := next
    exact List.forall_mem_cons.mpr ⟨⟨s, mem, source⟩, ih⟩

/-- Steps leave at most `m` nodes. -/
def Few (steps : List Step) (m : Nat) : Prop :=
  ∀ nodes : List Nat, nodes.Nodup → (∀ q ∈ nodes, ∃ s ∈ steps, s.source = q) → nodes.length ≤ m

/-- Every way in the table is a walk that visits no node twice. -/
def Simple (steps : List Step) (w : Nat) (t : Table) (x : State) : Prop :=
  ∀ q v, find q t = some v → ∃ before n, Trail steps w t x before (q, n) ∧
    v = w * n + before.length ∧ (q :: before.map Prod.fst).Nodup

theorem Simple.short (few : Few steps m) (h : Trail steps w t x before y)
    (once : (y.1 :: before.map Prod.fst).Nodup) : before.length ≤ m := by
  simpa using few _ (List.nodup_cons.mp once).2 h.leaves

/-- A better way by one more step still visits no node twice. -/
theorem Simple.raise (few : Few steps m) (none : ¬ Loop steps m x) (large : m < w)
    (h : Simple steps w t x) {s : Step} (mem : s ∈ steps) {v : Nat}
    (found : find s.source t = some v) (enough : w * s.take ≤ v)
    (raised : raise s.target (v - w * s.take + (w * s.give + 1)) t = some u) :
    (v - w * s.take + (w * s.give + 1)) % w ≤ m ∧ Simple steps w u x := by
  obtain ⟨before, n, trail, rfl, once⟩ := h _ _ found
  obtain ⟨less, values⟩ := raise_some raised
  have grow := raise_extends raised
  have length : before.length + 1 ≤ m := by
    have := few _ once (List.forall_mem_cons.mpr ⟨⟨s, mem, rfl⟩, trail.leaves⟩)
    simpa using this
  have le : s.take ≤ n := by
    refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := w) ?_)
    rw [Nat.mul_succ]
    omega
  rw [value le] at less values ⊢
  have longer : Trail steps w u x ((s.source, n) :: before) (s.target, n - s.take + s.give) :=
    .step (trail.mono grow) ⟨s, mem, rfl, le, rfl⟩ ⟨_, by simp [values], Nat.le_refl _⟩
  refine ⟨?_, fun q v found => ?_⟩
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    exact length
  · rw [values] at found
    split at found
    · next same =>
      subst same
      cases found
      refine ⟨_, _, longer, rfl, List.nodup_cons.mpr ⟨fun again => none ?_, once⟩⟩
      obtain ⟨y, mem, back⟩ := List.mem_map.mp
        (show s.target ∈ ((s.source, n) :: before).map _ from again)
      obtain ⟨i, j, first, rest, total, k, known, le⟩ := longer.split y mem
      rw [List.length_cons] at total
      refine ⟨i, j, y, _, first, rest, back.symm, ?_, by omega⟩
      simp only [back, values, ite_true, Option.some.injEq] at known
      refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := w) ?_)
      show w * y.2 < w * (n - s.take + s.give + 1)
      rw [Nat.mul_succ]
      omega
    · obtain ⟨before, n, trail, e, once⟩ := h _ _ found
      exact ⟨before, n, trail.mono grow, e, once⟩

theorem round_simple (few : Few steps m) (none : ¬ Loop steps m x) (large : m < w)
    (part : List Step) (sub : ∀ s ∈ part, s ∈ steps) (c : Bool) (h : Simple steps w t x) :
    ∃ d u, round w m (part.map (Step.scale w)) c t = some (d, u) ∧ Simple steps w u x := by
  induction part generalizing c t with
  | nil => exact ⟨c, t, rfl, h⟩
  | cons s part ih =>
    have rest {t : Table} := ih (t := t) fun s mem => sub s (.tail _ mem)
    simp only [List.map_cons, round, Step.scale, settle_eq]
    split
    · exact rest c h
    · next v found =>
      cases enough : Nat.ble (w * s.take) v with
      | false => exact rest c h
      | true =>
        simp only [Bool.cond_true]
        split
        · exact rest c h
        · next r raised =>
          obtain ⟨short, simple⟩ := h.raise few none large (sub s (.head _)) found
            (Nat.le_of_ble_eq_true enough) raised
          rw [Nat.ble_eq_true_of_le short]
          exact rest true simple

/-- The table knows every walk of at most `k` steps. -/
def Covers (steps : List Step) (w k : Nat) (t : Table) (x : State) : Prop :=
  ∀ j ≤ k, ∀ y, Walk steps x j y → Known w t j y

theorem grows_simple (few : Few steps m) (none : ¬ Loop steps m x) (large : m < w) (n : Nat)
    (h : Simple steps w t x) (known : Covers steps w k t x) (le : k ≤ m) (enough : m < k + n) :
    grows w m (steps.map (Step.scale w)) n t = false := by
  induction n generalizing k t with
  | zero => omega
  | succ n ih =>
    obtain ⟨d, u, e, simple⟩ := round_simple few none large steps (fun _ h => h) false h
    have done := round_improves _ e
    rw [grows, e]
    cases d with
    | false => rfl
    | true =>
      -- The value that has grown belongs to a walk of at most `m` steps.
      have more : k < m := by
        refine Nat.lt_of_le_of_ne le fun all => ?_
        subst all
        obtain c | ⟨q, v, found, less⟩ := done.changed rfl
        · contradiction
        · obtain ⟨before, n, trail, rfl, once⟩ := simple _ _ found
          obtain ⟨v, old, le⟩ := known _ (Simple.short few trail once) _ trail.walk.1
          exact Nat.not_lt_of_le le (less v old)
      refine ih simple (fun j le y walk => ?_) more (by omega)
      cases walk with
      | stay => exact (known 0 (Nat.zero_le _) _ .stay).mono done.grow
      | step before next => exact done.next next (known _ (by omega) _ before)

/-! ### The plan -/

theorem sources_mem (steps : List Step) (found : List Nat) :
    (∀ q ∈ found, q ∈ sources steps found) ∧ ∀ s ∈ steps, s.source ∈ sources steps found := by
  induction steps generalizing found with
  | nil => exact ⟨fun _ h => h, by simp⟩
  | cons s steps ih =>
    rw [sources]
    cases old : found.any (Nat.beq s.source) with
    | true =>
      obtain ⟨q, mem, same⟩ := List.any_eq_true.mp old
      cases Nat.eq_of_beq_eq_true same
      exact ⟨(ih found).1, List.forall_mem_cons.mpr ⟨(ih found).1 _ mem, (ih found).2⟩⟩
    | false =>
      have ⟨kept, rest⟩ := ih (s.source :: found)
      exact ⟨fun q h => kept q (.tail _ h), List.forall_mem_cons.mpr ⟨kept _ (.head _), rest⟩⟩

theorem sources_few (steps : List Step) : Few steps (sources steps []).length := by
  intro nodes once sub
  refine once.length_le_of_subset fun q h => ?_
  obtain ⟨s, mem, rfl⟩ := sub q h
  exact (sources_mem steps []).2 s mem

theorem largest_le (steps : List Step) (n : Nat) :
    n ≤ largest steps n ∧ ∀ s ∈ steps, s.take ≤ largest steps n := by
  induction steps generalizing n with
  | nil => exact ⟨Nat.le_refl n, by simp⟩
  | cons s steps ih =>
    rw [largest]
    cases le : Nat.ble s.take n with
    | true =>
      have := Nat.le_of_ble_eq_true le
      exact ⟨(ih n).1, List.forall_mem_cons.mpr ⟨Nat.le_trans this (ih n).1, (ih n).2⟩⟩
    | false =>
      have : n ≤ s.take := Nat.le_of_not_le fun h => by simp [Nat.ble_eq_true_of_le h] at le
      exact ⟨Nat.le_trans this (ih _).1, List.forall_mem_cons.mpr (ih _)⟩

theorem scale_eq {α : Type} (steps : List Step) (go : List Step → α) :
    scale w steps go = go (steps.map (Step.scale w)) := by
  induction steps generalizing go with
  | nil => rfl
  | cons s steps ih => simp only [scale, settle_eq, ih, List.map_cons, Step.scale]

/-- The plan for the steps. -/
def planned (steps : List Step) : Plan :=
  let nodes := (sources steps []).length
  ⟨nodes, Nat.log2 (nodes * largest steps 0) + 1, steps.map (Step.scale (nodes + 2))⟩

theorem plan_eq {α : Type} (steps : List Step) (go : Plan → α) :
    plan steps go = go (planned steps) := by
  simp only [plan, settle_eq, scale_eq, planned]

theorem endless_or (steps : List Step) (node reserve : Nat) :
    if (planned steps).endless node reserve
    then Loop steps (sources steps []).length (node, reserve)
    else ¬ Endless steps (node, reserve) := by
  have start : Known ((sources steps []).length + 2)
      [(node, ((sources steps []).length + 2) * reserve)] 0 (node, reserve) :=
    ⟨_, by simp [find], Nat.le_refl _⟩
  simp only [Plan.endless, planned, settle_eq]
  split
  · next yes =>
    refine Classical.byContradiction fun none => ?_
    refine Bool.noConfusion (yes.symm.trans
      (grows_simple (sources_few steps) none (by omega) _ ?_ ?_ (Nat.zero_le _) (by omega)))
    · intro q v found
      simp only [find] at found
      cases same : Nat.beq node q with
      | false => simp [same] at found
      | true =>
        cases Nat.eq_of_beq_eq_true same
        simp only [same, Bool.cond_true, Option.some.injEq] at found
        exact ⟨[], reserve, .stay start, found.symm, by simp⟩
    · intro j le y walk
      cases Nat.le_zero.mp le
      cases walk
      exact start
  · next no => exact grows_false start (Bool.eq_false_of_ne_true no)

theorem endless_exact (steps : List Step) (node reserve : Nat) :
    (planned steps).endless node reserve ↔ Endless steps (node, reserve) := by
  have := endless_or steps node reserve
  split at this
  · next yes => exact ⟨fun _ => this.endless, fun _ => yes⟩
  · next no => exact ⟨fun yes => absurd yes no, fun h => absurd h this⟩

theorem Endless.loop {node reserve : Nat} (h : Endless steps (node, reserve)) :
    Loop steps (sources steps []).length (node, reserve) := by
  have := endless_or steps node reserve
  rwa [ite_eq_left ((endless_exact ..).mpr h)] at this

/-! ### The least reserve -/

/-- Each step takes at most `n`. So a walk of `k` steps is possible from `k * n`. -/
theorem Walk.cheap {n : Nat} (le : ∀ s ∈ steps, s.take ≤ n) (h : Walk steps x k y) {r : Nat}
    (enough : k * n ≤ r) :
    ∃ p, Walk steps (x.1, r) k (y.1, p) ∧ p + x.2 = y.2 + r ∧ r ≤ p + k * n := by
  induction h with
  | stay => exact ⟨r, .stay, Nat.add_comm .., Nat.le_add_right ..⟩
  | @step k y z _ next ih =>
    obtain ⟨s, mem, source, possible, rfl⟩ := next
    rw [Nat.succ_mul] at enough ⊢
    obtain ⟨p, walk, same, lost⟩ := ih (by omega)
    have := le s mem
    refine ⟨_, walk.step ⟨s, mem, source, by dsimp only; omega, rfl⟩, ?_, by dsimp only; omega⟩
    dsimp only
    omega

theorem Loop.cheap {n node r : Nat} (le : ∀ s ∈ steps, s.take ≤ n)
    (h : Loop steps m (node, r)) : Loop steps m (node, m * n) := by
  obtain ⟨i, j, y, z, before, circuit, back, more, total⟩ := h
  have parts : i * n + (j + 1) * n ≤ m * n := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right n total
  obtain ⟨p, before, same, lost⟩ := before.cheap le (r := m * n) (by omega)
  obtain ⟨q, circuit, other, _⟩ := circuit.cheap le (r := p) (by omega)
  exact ⟨i, j, _, _, before, circuit, back, by dsimp only; omega, total⟩

theorem Endless.mono {node i j : Nat} (le : i ≤ j) (h : Endless steps (node, i)) :
    Endless steps (node, j) := by
  have := h.more (j - i)
  rwa [Runs.more, Nat.add_sub_cancel' le] at this

/-- The search finds the least number with a property that all greater numbers have too. -/
theorem search_exact {good : Nat → Prop} {test : Nat → Bool} (mono : ∀ i j, i ≤ j → good i → good j)
    (same : ∀ n, test n ↔ good n) (digits base : Nat) (below : ∀ i < base, ¬ good i)
    (above : good (base + 2 ^ digits - 1)) :
    good (search test digits base) ∧ ∀ i < search test digits base, ¬ good i := by
  induction digits generalizing base with
  | zero => exact ⟨above, below⟩
  | succ digits ih =>
    have pos := Nat.two_pow_pos digits
    rw [Nat.pow_succ] at above
    simp only [search, settle_eq]
    cases yes : test (base + 2 ^ digits - 1) with
    | true => exact ih base below ((same _).mp yes)
    | false =>
      have no : ¬ good (base + 2 ^ digits - 1) := fun h => by simp [(same _).mpr h] at yes
      refine ih _ (fun i lt h => no (mono i _ (by omega) h)) ?_
      rwa [show base + 2 ^ digits + 2 ^ digits - 1 = base + 2 ^ digits * 2 - 1 by omega]

theorem enough_digits {node r : Nat} (h : Endless steps (node, r)) :
    Endless steps (node, 2 ^ (planned steps).digits - 1) := by
  refine ((Loop.cheap (largest_le steps 0).2 h.loop).endless).mono (Nat.le_sub_one_of_lt ?_)
  exact Nat.lt_log2_self

theorem Query.exact (steps : List Step) (q : Query) :
    q.read steps = (q.eval (planned steps)).map fun n => (n : Rat) := by
  cases q with
  | endless node reserve =>
    cases reserve with
    | none => rfl
    | some r =>
      simp only [read, eval, Option.map_some, ← endless_exact]
      cases (planned steps).endless node r <;> rfl
  | least node =>
    simp only [read, eval]
    cases yes : (planned steps).endless node (2 ^ (planned steps).digits - 1) with
    | false =>
      rw [dite_eq_right]
      · rfl
      · rintro ⟨n, h, _⟩
        simp [(endless_exact ..).mpr (enough_digits h)] at yes
    | true =>
      obtain ⟨good, first⟩ := search_exact (good := fun n => Endless steps (node, n))
        (fun _ _ => Endless.mono) (endless_exact steps node) (planned steps).digits 0 (by simp)
        (by rw [Nat.zero_add]; exact (endless_exact ..).mp yes)
      have h : ∃ n, Least steps node n :=
        ⟨_, good, fun k h => Nat.le_of_not_lt fun lt => first k lt h⟩
      rw [dite_eq_left h]
      have := Nat.le_antisymm (h.choose_spec.2 _ good)
        (Nat.le_of_not_lt fun lt => first _ lt h.choose_spec.1)
      rw [this]
      rfl

theorem results_eq (p : Plan) (queries : List Query) :
    results p queries = queries.map fun q => (q.eval p).map fun n => (n : Rat) := by
  induction queries with
  | nil => rfl
  | cons q queries ih =>
    rw [results, List.map_cons, ← ih]
    cases q.eval p <;> simp [settle_eq]

theorem exact (steps : List (Option Step)) (queries : List Query) :
    reading steps queries = solve steps queries := by
  rw [reading, solve]
  cases steps.mapM id with
  | none => rfl
  | some steps =>
    show _ = plan steps fun p => results p queries
    rw [plan_eq, results_eq]
    exact List.map_congr_left fun q _ => q.exact steps

end Problema.Runs

namespace Problema.Standard.Processes

structure Input where
  steps : List (Option Runs.Step)
  queries : List Runs.Query
  bound : Option Rat

noncomputable def reference (i : Input) : Spec Rat Rat :=
  Rationals.values (Runs.reading i.steps i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Runs.solve i.steps i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Runs.exact i.steps i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Processes
