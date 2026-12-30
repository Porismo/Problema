import Problema.Seek
/-!
The answers to questions about solutions, from a list of all solutions: how many there are, a sum,
the least value of an expression and so on. The theorems say that they are the answers that
`Problema.General` defines.
-/

namespace Problema.General

/-! ### The only value -/

theorem the_eq {p : Value → Prop} {v : Value} (h : p v) (u : ∀ w, p w → w = v) : the p = some v :=
  by
  have e : ∃ v, p v ∧ ∀ w, p w → w = v := ⟨v, h, u⟩
  rw [the, dite_eq_left e]
  exact congrArg some (u _ e.choose_spec.1)

theorem the_some {p : Value → Prop} {v : Value} (h : the p = some v) : p v := by
  unfold the at h
  split at h
  · next e => cases h; exact e.choose_spec.1
  · contradiction

theorem the_none {p : Value → Prop} (h : ∀ v, ¬ p v) : the p = none := by
  rw [the, dite_eq_right]
  exact fun ⟨v, hv, _⟩ => h v hv

/-! ### Answers from a list of solutions -/

open Bounds (natural integer natural_eq integer_eq)

/-- Calculate a value, then go on. The kernel would do so only when it has to decide something
about the value, and a sum of many numbers would grow into one long expression. -/
noncomputable def Value.settle {α : Type} (v : Value) (f : Value → α) : α :=
  match v with
  | .int i => integer i fun i => f (.int i)
  | .ratio q => integer q.num fun n => natural q.den fun d => f (.ratio (mkRat n d))
  | v => f v

theorem settle_eq {α : Type} (v : Value) (f : Value → α) : v.settle f = f v := by
  cases v <;> simp [Value.settle, natural_eq, integer_eq, Rat.mkRat_self]

/-- A number in its only form. -/
def Value.normal : Value → Option Value
  | .int i => some (.int i)
  | .ratio q => some (.number q)
  | _ => none

/-- Combine all values with a first one. The result is undefined if one of them is. -/
noncomputable def fold (op : Value → Value → Option Value) :
    Value → List (Option Value) → Option Value
  | t, [] => some t
  | t, v :: vs => v.bind fun v => (op t v).bind fun t => t.settle fun t => fold op t vs

/-- Combine the values that are defined. -/
noncomputable def best (op : Value → Value → Option Value) :
    Option Value → List (Option Value) → Option Value
  | t, [] => t
  | none, v :: vs => best op (v.bind Value.normal) vs
  | some t, v :: vs =>
    match v.bind Value.normal with
    | none => best op (some t) vs
    | some v => (op t v).bind fun t => t.settle fun t => best op (some t) vs

noncomputable def size : Nat → List Env → Nat
  | n, [] => n
  | n, _ :: ys => natural (n + 1) fun n => size n ys

theorem size_eq : (n : Nat) → (ys : List Env) → size n ys = n + ys.length
  | _, [] => rfl
  | n, _ :: ys => by rw [size, natural_eq, size_eq, List.length_cons]; omega

noncomputable def counters : List (Nat × (List Env → Option Value)) := [
  (w!"count", fun ys => some (.int (size 0 ys))),
  (w!"exists", fun ys => some (.bit !ys.isEmpty))]

noncomputable def observers : List (Nat × (List (Option Value) → Option Value)) := [
  (w!"sum", fold (calculate Int.add Rat.add) (.int 0)),
  (w!"product", fold (calculate Int.mul Rat.mul) (.int 1)),
  (w!"min", best (calculate min min) none),
  (w!"max", best (calculate max max) none),
  (w!"unique", fun | [v] => v | _ => none),
  (w!"prove", fun vs => some (.bit (vs.all yes)))]

/-- The core library has this for every monad, with a proof that needs much more. -/
theorem mapM_cons {α β : Type} (f : α → Option β) (x : α) (l : List α) :
    (x :: l).mapM f = (f x).bind fun y => (l.mapM f).map (y :: ·) := by
  have go : ∀ (l : List α) (done : List β),
      List.mapM.loop f l done = (List.mapM.loop f l []).map (done.reverse ++ ·) := by
    intro l
    induction l with
    | nil => exact fun done => congrArg some (List.append_nil _).symm
    | cons x l ih =>
      intro done
      show (f x).bind (fun y => List.mapM.loop f l (y :: done)) =
        ((f x).bind fun y => List.mapM.loop f l [y]).map _
      cases f x with
      | none => rfl
      | some y =>
        show List.mapM.loop f l (y :: done) = (List.mapM.loop f l [y]).map _
        rw [ih (y :: done), ih [y], Option.map_map]
        refine congrArg (Option.map · _) (funext fun ys => ?_)
        show (y :: done).reverse ++ ys = done.reverse ++ ([y].reverse ++ ys)
        rw [List.reverse_cons, List.append_assoc]
        rfl
  exact congrArg _ (funext fun y => go l [y])

/-- Two lists without repetitions that have the same members are the same up to their order. -/
theorem same_members {α : Type} : {xs ys : List α} → xs.Nodup → ys.Nodup →
    (∀ x, x ∈ xs ↔ x ∈ ys) → xs.Perm ys
  | [], [], _, _, _ => .nil
  | [], y :: _, _, _, h => nomatch (h y).mpr (.head _)
  | x :: xs, ys, hx, hy, h => by
    obtain ⟨a, b, rfl⟩ := List.append_of_mem ((h x).mp (.head _))
    have ⟨no, hx⟩ := List.nodup_cons.mp hx
    have ⟨ha, hb, ne⟩ := List.pairwise_append.mp hy
    have ⟨nb, hb⟩ := List.pairwise_cons.mp hb
    have rest : (a ++ b).Nodup :=
      List.pairwise_append.mpr ⟨ha, hb, fun y hy z hz => ne y hy z (.tail _ hz)⟩
    refine (List.Perm.cons x (same_members hx rest fun y => ⟨fun m => ?_, fun m => ?_⟩)).trans
      List.perm_middle.symm
    · rcases List.mem_append.mp ((h y).mp (.tail _ m)) with m' | m'
      · exact List.mem_append_left _ m'
      · rcases List.mem_cons.mp m' with rfl | m'
        · exact absurd m no
        · exact List.mem_append_right _ m'
    · have m' : y ∈ a ++ x :: b := (List.mem_append.mp m).elim (List.mem_append_left _) fun m =>
        List.mem_append_right _ (.tail _ m)
      refine (List.mem_cons.mp ((h y).mpr m')).resolve_left ?_
      rintro rfl
      rcases List.mem_append.mp m with m | m
      · exact ne y m y (.head _) rfl
      · exact nb y m rfl

theorem Complete.perm {s : Env → Prop} {xs ys : List Env} (h : Complete s xs) (k : Complete s ys) :
    xs.Perm ys :=
  same_members h.1 k.1 fun x => (h.2 x).trans (k.2 x).symm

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
    (h : Listed ns s r ys) {α : Type} {e : Env → α}
    (he : ∀ a b : Env, (∀ n, a.lookup n = b.lookup n) → e a = e b) :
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

end Problema.General
