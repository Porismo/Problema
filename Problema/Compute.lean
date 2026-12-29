import Problema.Depends
/-!
The computation of values. `run` finds the value of an expression by calculation and
by search. The theorems say that it is the value that `Problema.General` defines.
-/

namespace Problema.General

/-! ### Numbers -/

theorem number_int (i : Int) : Value.number i = .int i := by
  simp [Value.number]

theorem rational_number (q : Rat) : (Value.number q).rational = some q := by
  unfold Value.number
  split
  · next h => exact congrArg some (Rat.ext rfl h.symm)
  · rfl

theorem number_inj {p q : Rat} (h : Value.number p = Value.number q) : p = q := by
  have := congrArg Value.rational h
  rwa [rational_number, rational_number, Option.some.injEq] at this

/-- A calculation with integers gives the same as the calculation with fractions. -/
theorem calculate_number {whole : Int → Int → Int} {exact : Rat → Rat → Rat}
    (same : ∀ i j : Int, ((whole i j : Int) : Rat) = exact i j) {a b : Value} {p q : Rat}
    (ha : a.rational = some p) (hb : b.rational = some q) :
    calculate whole exact a b = some (.number (exact p q)) := by
  unfold calculate
  split
  · cases ha; cases hb
    rw [← same, number_int]
  · rw [ha, hb]; rfl

theorem calculate_none {whole exact} {a b : Value} (h : a.rational = none) :
    calculate whole exact a b = none := by
  unfold calculate
  split
  · contradiction
  · rw [h]; rfl

/-! ### The only value -/

theorem the_eq {p : Value → Prop} {v : Value} (h : p v) (u : ∀ w, p w → w = v) : the p = some v :=
  by
  have e : ∃ v, p v ∧ ∀ w, p w → w = v := ⟨v, h, u⟩
  rw [the, dite_eq_left e]
  exact congrArg some (u _ e.choose_spec.1)

theorem the_none {p : Value → Prop} (h : ∀ v, ¬ p v) : the p = none := by
  rw [the, dite_eq_right]
  exact fun ⟨v, hv, _⟩ => h v hv

/-! ### Answers from a list of solutions -/

/-! The kernel calculates a value only when it has to decide something about it. The
next functions make it do so at once, or a sum of many numbers would grow into one
long expression. -/

/-- Calculate `n`, then go on. -/
def natural {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | n + 1 => f (n + 1)

def integer {α : Type} (i : Int) (f : Int → α) : α :=
  match i with
  | .ofNat n => natural n fun n => f (.ofNat n)
  | .negSucc n => natural n fun n => f (.negSucc n)

def Value.settle {α : Type} (v : Value) (f : Value → α) : α :=
  match v with
  | .int i => integer i fun i => f (.int i)
  | .ratio q => integer q.num fun n => natural q.den fun d => f (.ratio (mkRat n d))
  | v => f v

theorem natural_eq {α : Type} (n : Nat) (f : Nat → α) : natural n f = f n := by
  cases n <;> rfl

theorem integer_eq {α : Type} (i : Int) (f : Int → α) : integer i f = f i := by
  cases i <;> simp [integer, natural_eq]

theorem settle_eq {α : Type} (v : Value) (f : Value → α) : v.settle f = f v := by
  cases v <;> simp [Value.settle, natural_eq, integer_eq, Rat.mkRat_self]

/-- A number in its only form. -/
def Value.normal : Value → Option Value
  | .int i => some (.int i)
  | .ratio q => some (.number q)
  | _ => none

/-- Combine all values with a first one. The result is undefined if one of them is. -/
def fold (op : Value → Value → Option Value) : Value → List (Option Value) → Option Value
  | t, [] => some t
  | t, v :: vs => v.bind fun v => (op t v).bind fun t => t.settle fun t => fold op t vs

/-- Combine the values that are defined. -/
def best (op : Value → Value → Option Value) : Option Value → List (Option Value) → Option Value
  | t, [] => t
  | none, v :: vs => best op (v.bind Value.normal) vs
  | some t, v :: vs =>
    match v.bind Value.normal with
    | none => best op (some t) vs
    | some v => (op t v).bind fun t => t.settle fun t => best op (some t) vs

def size : Nat → List Env → Nat
  | n, [] => n
  | n, _ :: ys => natural (n + 1) fun n => size n ys

theorem size_eq : (n : Nat) → (ys : List Env) → size n ys = n + ys.length
  | _, [] => rfl
  | n, _ :: ys => by rw [size, natural_eq, size_eq, List.length_cons]; omega

def counters : List (Nat × (List Env → Option Value)) := [
  (w!"count", fun ys => some (.int (size 0 ys))),
  (w!"exists", fun ys => some (.bit !ys.isEmpty))]

def observers : List (Nat × (List (Option Value) → Option Value)) := [
  (w!"sum", fold (calculate Int.add Rat.add) (.int 0)),
  (w!"product", fold (calculate Int.mul Rat.mul) (.int 1)),
  (w!"min", best (calculate min min) none),
  (w!"max", best (calculate max max) none),
  (w!"unique", fun | [v] => v | _ => none),
  (w!"prove", fun vs => some (.bit (vs.all yes)))]

theorem lookup_pair {α β : Type} {R : α → β → Prop} : (l : List (Nat × α)) → (m : List (Nat × β)) →
    l.map Prod.fst = m.map Prod.fst → (∀ p ∈ l.zip m, R p.1.2 p.2.2) → {w : Nat} → {a : α} →
    l.lookup w = some a → ∃ b, m.lookup w = some b ∧ R a b
  | (n, a) :: l, (k, b) :: m, h, all, w, c, e => by
    obtain ⟨rfl, h'⟩ := List.cons.inj h
    dsimp only [List.lookup] at e ⊢
    cases hw : w == n with
    | true => rw [hw] at e; cases e; exact ⟨b, rfl, all _ (.head _)⟩
    | false => rw [hw] at e; exact lookup_pair l m h' (fun p hp => all p (.tail _ hp)) e

theorem Complete.perm {s : Env → Prop} {xs ys : List Env} (h : Complete s xs) (k : Complete s ys) :
    xs.Perm ys :=
  (List.perm_ext_iff_of_nodup h.1 k.1).mpr fun x => (h.2 x).trans (k.2 x).symm

theorem Listed.empty {ns : List Nat} {s : Env → Prop} {r : Env} {ys : List Env}
    (h : Listed ns s r ys) : ys.isEmpty = false ↔ ∃ x, s x := by
  have mem := h.mem
  cases ys with
  | nil => simp at mem; simpa using mem
  | cons y ys => exact ⟨fun _ => ⟨_, (mem _).mp (.head _)⟩, fun _ => rfl⟩

theorem counted {w : Nat} {g} (hg : counters.lookup w = some g) :
    ∃ c, counting.lookup w = some c ∧ ∀ ns s r ys, Listed ns s r ys → c s = g ys := by
  refine lookup_pair (R := fun g c => ∀ ns s r ys, Listed ns s r ys → c s = g ys)
    counters counting rfl ?_ hg
  simp only [counters, counting, List.zip_cons_cons, List.zip_nil_right, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨fun ns s r ys h => ?_, fun ns s r ys h => ?_⟩
  · refine the_eq ⟨_, ⟨h.once, h.mem⟩, by simp [size_eq]⟩ ?_
    rintro _ ⟨xs, hx, rfl⟩
    rw [(hx.perm ⟨h.once, h.mem⟩).length_eq, List.length_map, size_eq, Nat.zero_add]
  · have := h.empty
    simp only [Option.some.injEq, Value.bit.injEq]
    cases e : ys.isEmpty <;> simp_all

/-! ### Sums and products -/

theorem fold_total {whole : Int → Int → Int} {exact : Rat → Rat → Rat}
    (same : ∀ i j : Int, ((whole i j : Int) : Rat) = exact i j) :
    (vs : List (Option Value)) → (t : Rat) → fold (calculate whole exact) (.number t) vs =
      (total exact t (vs.map fun v => v.bind Value.rational)).map .number
  | [], _ => rfl
  | v :: vs, t => by
    rw [fold, List.map_cons, total]
    cases v with
    | none => rfl
    | some a =>
      simp only [Option.bind_some]
      cases h : a.rational with
      | none =>
        have : calculate whole exact (.number t) a = none := by
          unfold calculate
          split
          · contradiction
          · rw [rational_number, h]; rfl
        rw [this]; rfl
      | some q =>
        rw [calculate_number same (rational_number t) h]
        simp only [Option.bind_some, settle_eq]
        exact fold_total same vs _

theorem total_perm {op : Rat → Rat → Rat} (swap : ∀ a b c, op (op a b) c = op (op a c) b)
    {ps qs : List (Option Rat)} (h : ps.Perm qs) : ∀ t, total op t ps = total op t qs := by
  induction h with
  | nil => exact fun _ => rfl
  | cons p _ ih => intro t; cases p <;> simp [total, ih]
  | swap p q ps => intro t; cases p <;> cases q <;> simp [total, swap]
  | trans _ _ h k => exact fun t => (h t).trans (k t)

/-- A list of solutions, with the values of an expression at them. -/
theorem Listed.observe {ns : List Nat} {s : Env → Prop} {r : Env} {ys : List Env}
    (h : Listed ns s r ys) {e : Fun} (he : ∀ a b : Env, (∀ n, a.lookup n = b.lookup n) →
      e a = e b) :
    (ys.map (arrange ns)).map (fun x => e (x ++ r)) = ys.map e := by
  rw [List.map_map]
  exact List.map_congr_left fun y hy => he _ _ (h.same y hy)

theorem combined {op : Rat → Rat → Rat} (swap : ∀ a b c, op (op a b) c = op (op a c) b)
    {start : Rat}
    {whole : Int → Int → Int} (same : ∀ i j : Int, ((whole i j : Int) : Rat) = op i j)
    {s : Env → Prop} {e : Fun} {xs : List Env} (h : Complete s xs) :
    the (Combined op start s e) = fold (calculate whole op) (.number start) (xs.map e) := by
  rw [fold_total same, List.map_map]
  cases t : (total op start (xs.map fun x => (e x).bind Value.rational)).map Value.number with
  | some v =>
    refine (the_eq ⟨xs, h, t⟩ ?_).trans t.symm
    rintro w ⟨zs, hz, k⟩
    rw [total_perm swap ((hz.perm h).map _), t] at k
    exact (Option.some.inj k).symm
  | none =>
    refine (the_none ?_).trans t.symm
    rintro w ⟨zs, hz, k⟩
    rw [total_perm swap ((hz.perm h).map _), t] at k
    contradiction

/-! ### Least and greatest values -/

/-- Combine the numbers in a list, and one before them. -/
def pick (op : Rat → Rat → Rat) : Option Rat → List Rat → Option Rat
  | t, [] => t
  | none, q :: qs => pick op (some q) qs
  | some t, q :: qs => pick op (some (op t q)) qs

theorem normal_number {v : Value} : v.normal = v.rational.map .number := by
  cases v <;> simp [Value.normal, Value.rational, number_int]

theorem best_pick {whole : Int → Int → Int} {op : Rat → Rat → Rat}
    (same : ∀ i j : Int, ((whole i j : Int) : Rat) = op i j) : (vs : List (Option Value)) →
    (t : Option Rat) → best (calculate whole op) (t.map .number) vs =
      (pick op t (vs.filterMap fun v => v.bind Value.rational)).map .number
  | [], t => by cases t <;> rfl
  | v :: vs, t => by
    have n : v.bind Value.normal = (v.bind Value.rational).map .number := by
      cases v <;> simp [normal_number]
    rw [List.filterMap_cons]
    cases t with
    | none =>
      rw [Option.map_none, best, n]
      cases v.bind Value.rational with
      | none => exact best_pick same vs none
      | some q => exact best_pick same vs (some q)
    | some t =>
      rw [Option.map_some, best, n]
      cases v.bind Value.rational with
      | none => exact best_pick same vs (some t)
      | some q =>
        simp only [Option.map_some, calculate_number same (rational_number t) (rational_number q),
          Option.bind_some, settle_eq]
        exact best_pick same vs (some (op t q))

/-- `op` picks the better one of two numbers. -/
structure Picks (op : Rat → Rat → Rat) (better : Rat → Rat → Prop) : Prop where
  one : ∀ p q, op p q = p ∨ op p q = q
  left : ∀ p q, better (op p q) p
  right : ∀ p q, better (op p q) q
  refl : ∀ p, better p p
  trans : ∀ {p q t}, better p q → better q t → better p t
  only : ∀ {p q}, better p q → better q p → p = q

theorem pick_spec {op : Rat → Rat → Rat} {better : Rat → Rat → Prop} (h : Picks op better) :
    (qs : List Rat) → (t : Option Rat) → match pick op t qs with
      | none => t.toList ++ qs = []
      | some q => q ∈ t.toList ++ qs ∧ ∀ u ∈ t.toList ++ qs, better q u
  | [], none => rfl
  | [], some t => by simp [pick, h.refl]
  | q :: qs, none => pick_spec h qs (some q)
  | q :: qs, some t => by
    have ih := pick_spec h qs (some (op t q))
    rw [pick]
    cases e : pick op (some (op t q)) qs with
    | none => rw [e] at ih; simp at ih
    | some b =>
      rw [e] at ih
      simp only [Option.toList_some, List.singleton_append, List.forall_mem_cons] at ih ⊢
      refine ⟨?_, h.trans ih.2.1 (h.left _ _), h.trans ih.2.1 (h.right _ _), ih.2.2⟩
      rcases List.mem_cons.mp ih.1 with k | k
      · rcases h.one t q with m | m <;> rw [k, m] <;> simp
      · simp [k]

theorem picked {op : Rat → Rat → Rat} {better : Rat → Rat → Prop} (h : Picks op better)
    {whole : Int → Int → Int} (same : ∀ i j : Int, ((whole i j : Int) : Rat) = op i j)
    {s : Env → Prop} {e : Fun} {xs : List Env} (hx : Complete s xs) :
    (the fun v => ∃ q, v = .number q ∧ Attained s e q ∧ ∀ t, Attained s e t → better q t) =
      best (calculate whole op) none (xs.map e) := by
  have mem : ∀ q, q ∈ (xs.map e).filterMap (fun v => v.bind Value.rational) ↔ Attained s e q := by
    intro q
    simp only [List.mem_filterMap, List.mem_map, Attained]
    constructor
    · rintro ⟨_, ⟨x, hm, rfl⟩, hq⟩; exact ⟨x, (hx.2 x).mp hm, hq⟩
    · rintro ⟨x, hm, hq⟩; exact ⟨_, ⟨x, (hx.2 x).mpr hm, rfl⟩, hq⟩
  rw [show (none : Option Value) = (none : Option Rat).map .number from rfl, best_pick same]
  have spec := pick_spec h ((xs.map e).filterMap fun v => v.bind Value.rational) none
  cases t : pick op none ((xs.map e).filterMap fun v => v.bind Value.rational) with
  | none =>
    rw [t] at spec
    refine the_none ?_
    rintro v ⟨q, -, hq, -⟩
    have := (mem q).mpr hq
    rw [show List.filterMap _ _ = [] from spec] at this
    nomatch this
  | some q =>
    rw [t] at spec
    refine the_eq ⟨q, rfl, (mem q).mp spec.1, fun t ht => spec.2 t ((mem t).mpr ht)⟩ ?_
    rintro _ ⟨u, rfl, hu, least⟩
    rw [h.only (least q ((mem q).mp spec.1)) (spec.2 u ((mem u).mpr hu))]

theorem picks_min : Picks min (· ≤ ·) where
  one _ _ := Std.min_eq_or
  left _ _ := Std.min_le_left
  right _ _ := Std.min_le_right
  refl _ := Rat.le_refl
  trans := Rat.le_trans
  only := Rat.le_antisymm

theorem picks_max : Picks max (fun p q => q ≤ p) where
  one _ _ := Std.max_eq_or
  left _ _ := Std.left_le_max
  right _ _ := Std.right_le_max
  refl _ := Rat.le_refl
  trans h k := Rat.le_trans k h
  only h k := Rat.le_antisymm k h

theorem cast_min (i j : Int) : ((min i j : Int) : Rat) = min (i : Rat) j := by
  rw [Rat.min_def, Int.min_def]
  simp only [Rat.intCast_le_intCast]
  split <;> rfl

theorem cast_max (i j : Int) : ((max i j : Int) : Rat) = max (i : Rat) j := by
  rw [Rat.max_def, Int.max_def]
  simp only [Rat.intCast_le_intCast]
  split <;> rfl

/-! ### All questions about an expression -/

theorem decided {p : Prop} {_ : Decidable p} {b : Bool} (h : p ↔ b = true) : decide p = b := by
  cases b <;> simp_all

theorem only_solution {s : Env → Prop} {e : Fun} {xs : List Env} (h : Complete s xs) :
    (the fun v => ∃ x, s x ∧ (∀ y, s y → y = x) ∧ e x = some v) =
      match xs.map e with
      | [v] => v
      | _ => none := by
  match xs, h with
  | [], h => exact the_none fun v ⟨x, hx, _⟩ => nomatch (h.2 x).mpr hx
  | [x], h =>
    have hx := (h.2 x).mp (.head _)
    have only : ∀ y, s y → y = x := fun y hy => List.mem_singleton.mp ((h.2 y).mpr hy)
    cases t : e x with
    | none =>
      refine (the_none ?_).trans t.symm
      rintro v ⟨y, hy, -, hv⟩
      rw [only y hy, t] at hv
      contradiction
    | some v =>
      refine (the_eq ⟨x, hx, only, t⟩ ?_).trans t.symm
      rintro w ⟨y, hy, -, hv⟩
      rw [only y hy, t] at hv
      exact (Option.some.inj hv).symm
  | x :: y :: xs, h =>
    refine the_none ?_
    rintro v ⟨z, -, only, -⟩
    have hx := only x ((h.2 x).mp (.head _))
    have hy := only y ((h.2 y).mp (.tail _ (.head _)))
    exact (List.nodup_cons.mp h.1).1 (hx.trans hy.symm ▸ .head _)

theorem observed {w : Nat} {g} (hg : observers.lookup w = some g) :
    ∃ c, observing.lookup w = some c ∧ ∀ s e xs, Complete s xs → c s e = g (xs.map e) := by
  refine lookup_pair (R := fun g c => ∀ s e xs, Complete s xs → c s e = g (xs.map e))
    observers observing rfl ?_ hg
  simp only [observers, observing, List.zip_cons_cons, List.zip_nil_right, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro s e xs h
  · exact combined (start := 0) (fun a b c => by grind) (fun i j => Rat.intCast_add i j) h
  · exact combined (start := 1) (fun a b c => by grind) (fun i j => Rat.intCast_mul i j) h
  · exact picked picks_min cast_min h
  · exact picked picks_max cast_max h
  · exact only_solution h
  · refine congrArg (some ∘ Value.bit) (decided ?_)
    rw [List.all_map, List.all_eq_true]
    simp only [Function.comp, yes_iff, h.2]

/-! ### The values of expressions -/

/-- The same values without repetition. -/
def once : List Value → List Value
  | [] => []
  | v :: vs => if (once vs).contains v then once vs else v :: once vs

/-- The integers from `l` to `h`. -/
def ints (l h : Int) : List Value := (List.range (h - l + 1).toNat).map fun i : Nat => .int (l + i)

/-- The integers from one number up to another. -/
def span (a b : Option Value) : List Value :=
  match a.bind Value.rational, b.bind Value.rational with
  | some l, some h => ints l.ceil h.floor
  | _, _ => []

/-- The answer to a question about other unknowns: a search, then a summary of what it found. -/
def reckon (w : Nat) (cs : List Choice) (ps : List Part) (es : List Fun) : Option Fun :=
  if (cs.map Choice.name).Nodup then
    (search cs ps).bind fun find =>
      match es with
      | [] => (counters.lookup w).map fun g r => g (find r)
      | [e] => (observers.lookup w).map fun g r => g ((find r).map e)
      | _ => none
  else none

/-- A family with a calculation that finds its results. -/
structure Solver extends Family where
  run : Items → Option Reading.Values
  exact : read = run

/-- What the solvers are about. -/
def families (library : List Solver) : List Family := library.map Solver.toFamily

variable (library : List Solver)

/-- The solver for a family. -/
def solver (w : Nat) : Option Solver := library.find? fun f => f.word == w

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

mutual
/-- The value of an expression. -/
def run : Data → Option Fun
  | .int i => some fun _ => some (.int i)
  | .bool b => some fun _ => some (.bit b)
  | .word w => some fun _ => some (.word w)
  | .object _ => none
  | .list .nil => none
  | .list (.cons (.word w) xs) => if w = w!"var" then unknown xs else compute w xs
  | .list (.cons _ _) => none

def compute (w : Nat) : Items → Option Fun
  | .nil => none
  | .cons (.object ds) (.cons d xs) => (choices ds).bind fun cs => (run d).bind fun rule =>
    (runs xs).bind fun es => reckon w cs ((split d).getD [⟨mentions d, rule⟩]) es
  | .cons (.object _) .nil => none
  | .cons x xs =>
    if w = w!"table" then
      match x, xs with
      | .list es, .cons (.list rs) .nil => (runs es).bind fun fs => (rows rs).map fun rs =>
          table fs rs
      | _, _ => none
    else
      match operators.lookup w with
      | some op => (run x).bind fun f => (runs xs).bind fun fs => op (f :: fs)
      | none => (solver library w).bind fun f =>
        (results f.run (.cons x xs)).map fun vs r => (vs r).bind only

def runs : Items → Option (List Fun)
  | .nil => some []
  | .cons x xs => (run x).bind fun f => (runs xs).map fun fs => f :: fs

/-- The parts of a rule that `and` joins. They can be tested one by one. -/
def split : Data → Option (List Part)
  | .list (.cons (.word w) xs) => if w = w!"and" then splits xs else none
  | _ => none

def splits : Items → Option (List Part)
  | .nil => some []
  | .cons x xs => (run x).bind fun f => (splits xs).map fun ps =>
    (split x).getD [⟨mentions x, f⟩] ++ ps

/-- The values in a domain, if they can be listed. -/
def pool : Data → Option (Env → List Value)
  | .list xs => (runs xs).map fun fs r => once (fs.filterMap fun f => f r)
  | .object (.cons n (.list xs) .nil) =>
    if n = w!"range" then
      (runs xs).bind fun
      | [a, b] => some fun r => span (a r) (b r)
      | _ => none
    else if n = w!"from" then
      (supply library xs).bind fun (f, ys) => (results f.run ys).map fun vs r => once
        ((vs r).getD [])
    else none
  | _ => none

def choices : Fields → Option (List Choice)
  | .nil => some []
  | .cons n d ds => (pool d).bind fun vs => (choices ds).map fun cs => ⟨n, mentions d, vs⟩ :: cs
end

/-! ### The computed values are the defined values -/

theorem mem_once {v : Value} : {vs : List Value} → (v ∈ once vs ↔ v ∈ vs)
  | [] => Iff.rfl
  | w :: vs => by
    rw [once]
    split
    · next h =>
      rw [List.contains_iff_mem, mem_once] at h
      rw [mem_once, List.mem_cons]
      exact ⟨.inr, fun h' => h'.elim (· ▸ h) id⟩
    · rw [List.mem_cons, List.mem_cons, mem_once]

theorem nodup_once : (vs : List Value) → (once vs).Nodup
  | [] => .nil
  | w :: vs => by
    rw [once]
    split
    · exact nodup_once vs
    · next h =>
      rw [List.contains_iff_mem] at h
      exact List.nodup_cons.mpr ⟨h, nodup_once vs⟩

theorem mem_ints {l h : Int} {v : Value} : v ∈ ints l h ↔ ∃ i, v = .int i ∧ l ≤ i ∧ i ≤ h := by
  simp only [ints, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨_, rfl, by omega, by omega⟩
  · rintro ⟨i, rfl, _, _⟩; exact ⟨(i - l).toNat, by omega, by congr; omega⟩

theorem mem_span {a b : Option Value} {v : Value} : v ∈ span a b ↔ Between a b v := by
  unfold span Between
  split
  · next l h ha hb =>
    simp only [mem_ints, ha, hb, Option.some.injEq]
    constructor
    · rintro ⟨i, rfl, k, m⟩
      exact ⟨i, l, h, rfl, rfl, rfl, Rat.ceil_le_iff.mp k, Rat.le_floor_iff.mp m⟩
    · rintro ⟨i, _, _, rfl, rfl, rfl, k, m⟩
      exact ⟨i, rfl, Rat.ceil_le_iff.mpr k, Rat.le_floor_iff.mpr m⟩
  · next no =>
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨_, l, h, -, ha, hb, -⟩
    exact no l h ha hb

theorem nodup_span (a b : Option Value) : (span a b).Nodup := by
  unfold span
  split
  · refine List.Pairwise.map _ ?_ List.nodup_range
    intro i j ne e
    have := Value.int.inj e
    omega
  · exact .nil

theorem reckon_correct {w : Nat} {cs : List Choice} {ps : List Part} {es : List Fun} {f : Fun}
    (h : reckon w cs ps es = some f) (hc : ∀ c ∈ cs, c.Sound) (hp : ∀ p ∈ ps, p.Sound) {rule : Fun}
    (hr : ∀ y, rule y = some (.bit true) ↔ ∀ p ∈ ps, p.value y = some (.bit true))
    (he : ∀ e ∈ es, ∀ a b : Env, (∀ n, a.lookup n = b.lookup n) → e a = e b)
    {row : Env → Env → Prop} (hrow : ∀ r x, row r x ↔ Row cs r x) : ask w row
      (rule :: es) = some f := by
  unfold reckon at h
  split at h
  · next nd =>
    obtain ⟨find, found, h⟩ := Option.bind_eq_some_iff.mp h
    have listed : ∀ r, Listed (cs.map Choice.name) (solutions row rule r) r (find r) := by
      intro r
      have : solutions row rule r = fun x => Row cs (x ++ r) x ∧ ∀ p ∈ ps, p.value (x ++ r) = some
        (.bit true) := by
        funext x
        exact propext (and_congr (hrow _ _) (hr _))
      exact this ▸ search_listed found hc hp nd r
    split at h
    · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨c, hc, eq⟩ := counted hg
      rw [ask, hc]
      exact congrArg some (funext fun r => eq _ _ _ _ (listed r))
    · next e _ =>
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨c, hc, eq⟩ := observed hg
      rw [ask, hc]
      refine congrArg some (funext fun r => ?_)
      rw [← (listed r).observe (he e (.head _))]
      exact eq _ _ _ ⟨(listed r).once, (listed r).mem⟩
    · contradiction
  · contradiction

theorem chain_both : (fs : List Fun) → {f : Fun} → chain both fs = some f → ∀ y,
    (f y = some (.bit true) ↔ ∀ g ∈ fs, g y = some (.bit true))
  | [], _, h, _ => by simp [chain] at h
  | [_], _, h, _ => by simp [chain] at h
  | f :: g :: fs, _, h, y => by
    cases h
    have both_iff : ∀ a b, both a b = some (.bit true) ↔ a = some (.bit true) ∧ b = some
      (.bit true) := by
      intro a b
      unfold both
      split <;> simp_all
    have : ∀ (gs : List Fun) (f : Fun), gs.foldl (fun f g r => both (f r) (g r)) f y = some
      (.bit true) ↔
        f y = some (.bit true) ∧ ∀ g ∈ gs, g y = some (.bit true) := by
      intro gs
      induction gs with
      | nil => simp
      | cons g gs ih => intro f; rw [List.foldl_cons, ih, both_iff]; simp [and_assoc]
    rw [this]
    simp

variable {library : List Solver}

/-- The operations whose first argument does not declare names. -/
theorem plain_correct {w : Nat} (x : Data) {xs : Items} {f : Fun}
    (h : compute library w (.cons x xs) = some f) (hx : ∀ ds, x ≠ .object ds)
    (one : ∀ {f}, run library x = some f → term (families library) x = some f)
    (many : ∀ {fs}, runs library xs = some fs → terms (families library) xs = some fs)
    (row : ∀ es, x = .list es → ∀ {fs}, runs library es = some fs → terms (families library) es = some fs) :
    operation (families library) w (.cons x xs) = some f := by
  rw [compute.eq_def] at h
  rw [operation.eq_def]
  split at h
  · contradiction
  · next he => cases he; exact absurd rfl (hx _)
  · next he => cases he; exact absurd rfl (hx _)
  · next y ys _ _ he =>
    cases he
    split
    · next he => cases he
    · next he => cases he; exact absurd rfl (hx _)
    · next he =>
      cases he
      split at h
      · next hw =>
        rw [ite_eq_left hw]
        split at h
        · obtain ⟨fs, hf, h⟩ := Option.bind_eq_some_iff.mp h
          simp only [row _ rfl hf]
          exact h
        · contradiction
      · next hw =>
        rw [ite_eq_right hw]
        split at h
        · next op ho =>
          obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨fs, hf, h⟩ := Option.bind_eq_some_iff.mp h
          simp only [ho, one hg, many hf]
          exact h
        · next ho =>
          obtain ⟨F, hF, h⟩ := Option.bind_eq_some_iff.mp h
          simp only [ho, family_solver, hF, Option.map_some, Option.bind_some, F.exact]
          exact h

/-- A rule that `and` joins from several parts. -/
theorem compute_and {xs : Items} {ps : List Part} (hs : splits library xs = some ps) {f : Fun}
    (h : compute library w!"and" xs = some f) :
    ∃ fs, runs library xs = some fs ∧ chain both fs = some f := by
  cases xs with
  | nil => simp [compute] at h
  | cons x xs =>
    have plain (hx : ∀ ds, x ≠ .object ds) : ∃ fs, runs library (.cons x xs) = some fs ∧
        chain both fs = some f := by
      rw [compute.eq_def] at h
      split at h
      · contradiction
      · next he => cases he; exact absurd rfl (hx _)
      · next he => cases he; exact absurd rfl (hx _)
      · next he =>
        cases he
        rw [ite_eq_right (by decide)] at h
        rw [show operators.lookup w!"and" = some (chain both) from rfl] at h
        obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨fs, hf, h⟩ := Option.bind_eq_some_iff.mp h
        exact ⟨g :: fs, by rw [runs, hg, hf]; rfl, h⟩
    cases x with
    | object ds => simp [splits, run] at hs
    | _ => exact plain fun _ h => nomatch h

theorem defined_congr {a b : Env} : {fs : List Fun} → (∀ f ∈ fs, f a = f b) →
    (fs.filterMap fun f => f a) = fs.filterMap fun f => f b
  | [], _ => rfl
  | f :: fs, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h f (.head _),
      defined_congr fun g hg => h g (.tail _ hg)]

/-- A rule as its only part. -/
theorem whole_correct {d : Data} {f : Fun} (h : term (families library) d = some f) :
    (∀ p ∈ (none : Option (List Part)).getD [⟨mentions d, f⟩], p.Sound) ∧
      ∀ y, f y = some (.bit true) ↔ ∀ p ∈ (none : Option (List Part)).getD [⟨mentions d, f⟩],
        p.value y = some (.bit true) := by
  simp only [Option.getD_none, List.mem_singleton, forall_eq, implies_true, and_true]
  exact fun _ _ e => term_agree d h e

mutual
theorem run_correct : (d : Data) → {f : Fun} → run library d = some f → term (families library) d = some f
  | .int _, _, h => by rw [run] at h; rw [term]; exact h
  | .bool _, _, h => by rw [run] at h; rw [term]; exact h
  | .word _, _, h => by rw [run] at h; rw [term]; exact h
  | .object _, _, h => by rw [run] at h; contradiction
  | .list .nil, _, h => by rw [run] at h; contradiction
  | .list (.cons (.word w) xs), _, h => by
    rw [run] at h
    rw [term]
    split at h
    · next hw => rw [ite_eq_left hw]; exact h
    · next hw => rw [ite_eq_right hw]; exact compute_correct w xs h
  | .list (.cons (.int _) _), _, h => by simp [run] at h
  | .list (.cons (.bool _) _), _, h => by simp [run] at h
  | .list (.cons (.list _) _), _, h => by simp [run] at h
  | .list (.cons (.object _) _), _, h => by simp [run] at h

theorem compute_correct (w : Nat) : (xs : Items) → {f : Fun} → compute library w xs = some f →
    operation (families library) w xs = some f
  | .nil, _, h => by rw [compute] at h; contradiction
  | .cons (.object _) .nil, _, h => by simp [compute] at h
  | .cons (.object ds) (.cons d xs), f, h => by
    rw [compute] at h
    obtain ⟨cs, hcs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rule, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨es, he, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨row, hrow, same, sound, -⟩ := choices_correct ds hcs
    have he := runs_correct xs he
    have hr' := run_correct d hr
    have parts := split_correct d hr
    rw [operation, hrow, terms, hr', he]
    refine reckon_correct h sound parts.1 parts.2 (fun e m a b k => ?_) same
    exact terms_agree xs he (fun n _ => k n) e m
  | .cons (.word w) xs, _, h => plain_correct (.word w) h nofun (fun h => run_correct _ h)
    (fun h => runs_correct xs h) nofun
  | .cons (.int w) xs, _, h => plain_correct (.int w) h nofun (fun h => run_correct _ h)
    (fun h => runs_correct xs h) nofun
  | .cons (.bool w) xs, _, h => plain_correct (.bool w) h nofun (fun h => run_correct _ h)
    (fun h => runs_correct xs h) nofun
  | .cons (.list es) xs, _, h => plain_correct (.list es) h nofun (fun h => run_correct _ h)
    (fun h => runs_correct xs h) fun _ he _ hf => by cases he; exact runs_correct es hf

theorem runs_correct : (xs : Items) → {fs : List Fun} → runs library xs = some fs →
    terms (families library) xs = some fs
  | .nil, _, h => by rw [runs] at h; rw [terms]; exact h
  | .cons x xs, _, h => by
    rw [runs] at h
    obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fs, hfs, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [terms, run_correct x hf, runs_correct xs hfs]
    rfl

/-- The parts of a rule are true together exactly if the rule is true. -/
theorem split_correct : (d : Data) → {f : Fun} → run library d = some f →
    (∀ p ∈ (split library d).getD [⟨mentions d, f⟩], p.Sound) ∧ ∀ y, f y = some (.bit true) ↔
      ∀ p ∈ (split library d).getD [⟨mentions d, f⟩], p.value y = some (.bit true)
  | .list (.cons (.word w) xs), f, h => by
    cases hs : split library (.list (.cons (.word w) xs)) with
    | none => exact whole_correct (run_correct _ h)
    | some ps =>
      rw [split] at hs
      split at hs
      · next hw =>
        subst hw
        rw [run, ite_eq_right (by decide)] at h
        obtain ⟨fs, hf, h⟩ := compute_and hs h
        obtain ⟨qs, hq, sound, all⟩ := splits_correct xs hf
        cases hq.symm.trans hs
        exact ⟨sound, fun y => (chain_both fs h y).trans (all y)⟩
      · contradiction
  | .word w, f, h => by rw [split]; exact whole_correct (run_correct (.word w) h); nofun
  | .int i, f, h => by rw [split]; exact whole_correct (run_correct (.int i) h); nofun
  | .bool b, f, h => by rw [split]; exact whole_correct (run_correct (.bool b) h); nofun
  | .object _, _, h => by rw [run] at h; contradiction
  | .list .nil, _, h => by rw [run] at h; contradiction
  | .list (.cons (.int _) _), _, h => by simp [run] at h
  | .list (.cons (.bool _) _), _, h => by simp [run] at h
  | .list (.cons (.list _) _), _, h => by simp [run] at h
  | .list (.cons (.object _) _), _, h => by simp [run] at h

theorem splits_correct : (xs : Items) → {fs : List Fun} → runs library xs = some fs →
    ∃ ps, splits library xs = some ps ∧ (∀ p ∈ ps, p.Sound) ∧
      ∀ y, (∀ f ∈ fs, f y = some (.bit true)) ↔ ∀ p ∈ ps, p.value y = some (.bit true)
  | .nil, _, h => by rw [runs] at h; cases h; exact ⟨[], by rw [splits], by simp, by simp⟩
  | .cons x xs, _, h => by
    rw [runs] at h
    obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fs, hfs, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ps, hps, sound, all⟩ := splits_correct xs hfs
    have one := split_correct x hf
    refine ⟨_, by rw [splits, hf, hps]; rfl, fun p hp => ?_, fun y => ?_⟩
    · exact (List.mem_append.mp hp).elim (one.1 p) (sound p)
    · simp only [List.forall_mem_cons, List.mem_append, or_imp, forall_and, one.2 y, all y]

theorem pool_correct : (d : Data) → {vs : Env → List Value} → pool library d = some vs →
    ∃ D, domain (families library) d = some D ∧ (∀ r v, D r v ↔ v ∈ vs r) ∧ (∀ r, (vs r).Nodup) ∧
      ∀ a b, Agree (mentions d) a b → vs a = vs b
  | .list xs, _, h => by
    rw [pool] at h
    obtain ⟨fs, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    have hf := runs_correct xs hf
    refine ⟨_, by rw [domain, hf]; rfl, fun r v => ?_, fun r => nodup_once _, fun a b e => ?_⟩
    · rw [mem_once, List.mem_filterMap]
    · have same := terms_agree xs hf e.entries
      exact congrArg once (defined_congr same)
  | .object (.cons n (.list xs) .nil), _, h => by
    rw [pool] at h
    rw [domain]
    split at h
    · next hn =>
      rw [ite_eq_left hn]
      obtain ⟨fs, hf, h⟩ := Option.bind_eq_some_iff.mp h
      have hf := runs_correct xs hf
      rw [hf]
      split at h
      · next f g _ =>
        cases h
        refine ⟨_, rfl, fun r v => mem_span.symm, fun r => nodup_span _ _, fun a b e => ?_⟩
        rw [mentions, mentionedIn, mentionedIn] at e
        have same := terms_agree xs hf e.left.entries
        simp only [same _ (.head _), same _ (.tail _ (.head _))]
      · contradiction
    · next hn =>
      rw [ite_eq_right hn]
      split at h
      · next hm =>
        rw [ite_eq_left hm]
        obtain ⟨⟨F, ys⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨vs, hv, rfl⟩ := Option.map_eq_some_iff.mp h
        have hs := source_supply hs
        rw [hs]
        refine ⟨_, by rw [Option.bind_some]; dsimp only; rw [F.exact, hv]; rfl, fun r v => ?_,
          fun r => nodup_once _, fun a b e => ?_⟩
        · rw [mem_once]
          cases e : vs r <;> simp [e]
        · rw [mentions, mentionedIn, mentionedIn] at e
          simp only [results_agree hv (source_mentions hs ▸ e.left.entries)]
      · contradiction
  | .word _, _, h => by simp [pool] at h
  | .int _, _, h => by simp [pool] at h
  | .bool _, _, h => by simp [pool] at h
  | .object .nil, _, h => by simp [pool] at h
  | .object (.cons _ (.word _) _), _, h => by simp [pool] at h
  | .object (.cons _ (.int _) _), _, h => by simp [pool] at h
  | .object (.cons _ (.bool _) _), _, h => by simp [pool] at h
  | .object (.cons _ (.object _) _), _, h => by simp [pool] at h
  | .object (.cons _ (.list _) (.cons _ _ _)), _, h => by simp [pool] at h

theorem choices_correct : (ds : Fields) → {cs : List Choice} → choices library ds = some cs →
    ∃ row, frame (families library) ds = some row ∧ (∀ r x, row r x ↔ Row cs r x) ∧ (∀ c ∈ cs, c.Sound) ∧
      cs.map Choice.name = Fields.names ds
  | .nil, _, h => by
    rw [choices] at h
    cases h
    exact ⟨fun _ x => x = [], by rw [frame], fun _ _ => Iff.rfl, nofun, rfl⟩
  | .cons n d ds, _, h => by
    rw [choices] at h
    obtain ⟨vs, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨D, hD, mem, nd, dep⟩ := pool_correct d hv
    obtain ⟨row, hrow, same, sound, names⟩ := choices_correct ds hcs
    refine ⟨_, by rw [frame, hD, hrow]; rfl, fun r x => ?_, ?_, by simp [Fields.names, names]⟩
    · simp only [Row, mem, same]
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨dep, nd⟩
      · exact sound c hc
end

end Problema.General
