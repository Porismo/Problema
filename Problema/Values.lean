import Problema.Compute
/-!
The computed values are the defined values. `Finding.Right` says it for a value that is settled in
some rows only. Together with the value, what `Problema.Estimate` says about it is proved: the
limits of an inner question depend on it.
-/

namespace Problema.General
open Bounds

namespace Finding
/-- What a finding settles is so. -/
def Right {α : Type} : Finding α → (Env → α) → Prop
  | .sure g, f => g = f
  | .open g, f => ∀ r a, g r = some a → f r = a
end Finding

/-! ### Operators with parts that are not settled -/

/-- `a` is what is known about `b`, as far as it is settled. -/
def Below {α : Type} (a b : Option α) : Prop := a = none ∨ a = b

theorem Below.eq {α : Type} {a b : Option α} {v : α} (h : Below a b) (k : a = some v) :
    b = some v :=
  h.elim (fun e => nomatch e.symm.trans k) fun e => e ▸ k

theorem Below.map {α β : Type} (f : α → β) {a b : Option α} (h : Below a b) :
    Below (a.map f) (b.map f) := h.imp (congrArg _) (congrArg _)

theorem Below.bind {α β : Type} {f : α → Option β} {a b : Option α} (h : Below a b) :
    Below (a.bind f) (b.bind f) :=
  h.imp (congrArg fun a : Option α => a.bind f) (congrArg fun a : Option α => a.bind f)

/-- If more parts are settled, the value of an operator can only become settled. If all parts are,
it is the value. -/
def Steady {β : Type} (op : List Fun → Option (Env → Option β)) : Prop :=
  ∀ (L : List (Fun × Fun)) g, op (L.map Prod.fst) = some g → ∃ h, op (L.map Prod.snd) = some h ∧
    ∀ r, ((∀ p ∈ L, Below (p.1 r) (p.2 r)) → Below (g r) (h r)) ∧
      ((∀ p ∈ L, p.1 r = p.2 r) → g r = h r)

/-- An operator on two values that keeps to this. -/
def Grows (op : Option Value → Option Value → Option Value) : Prop :=
  ∀ {a b c d}, Below a c → Below b d → Below (op a b) (op c d)

theorem unary_steady (op) : Steady (unary op) := by
  intro L g h
  match L, h with
  | [(f, k)], h =>
    cases h
    exact ⟨_, rfl, fun r => ⟨fun e => (e _ (.head _)).bind,
      fun e => congrArg (·.bind op) (e _ (.head _))⟩⟩

theorem binary_steady {op} (grows : Grows op) : Steady (binary op) := by
  intro L g h
  match L, h with
  | [(f, k), (f', k')], h =>
    cases h
    refine ⟨_, rfl, fun r =>
      ⟨fun e => grows (e _ (.head _)) (e _ (.tail _ (.head _))), fun e => ?_⟩⟩
    exact congr (congrArg op (e _ (.head _))) (e _ (.tail _ (.head _)))

theorem fold_steady {op} (grows : Grows op) {r : Env} : (L : List (Fun × Fun)) → (f k : Fun) →
    ((∀ p ∈ L, Below (p.1 r) (p.2 r)) → Below (f r) (k r) →
      Below ((L.map Prod.fst).foldl (fun f g r => op (f r) (g r)) f r)
        ((L.map Prod.snd).foldl (fun f g r => op (f r) (g r)) k r)) ∧
    ((∀ p ∈ L, p.1 r = p.2 r) → f r = k r →
      (L.map Prod.fst).foldl (fun f g r => op (f r) (g r)) f r =
        (L.map Prod.snd).foldl (fun f g r => op (f r) (g r)) k r)
  | [], _, _ => ⟨fun _ h => h, fun _ h => h⟩
  | p :: L, f, k => by
    have ih := fold_steady grows (r := r) L (fun r => op (f r) (p.1 r)) fun r => op (k r) (p.2 r)
    exact ⟨fun e h => ih.1 (fun q m => e q (.tail _ m)) (grows h (e p (.head _))),
      fun e h => ih.2 (fun q m => e q (.tail _ m)) (congr (congrArg op h) (e p (.head _)))⟩

theorem chain_steady {op} (grows : Grows op) : Steady (chain op) := by
  intro L g h
  match L, h with
  | p :: q :: L, h =>
    cases h
    refine ⟨_, rfl, fun r => ?_⟩
    have := fold_steady grows (r := r) (q :: L) p.1 p.2
    exact ⟨fun e => this.1 (fun q m => e q (.tail _ m)) (e p (.head _)),
      fun e => this.2 (fun q m => e q (.tail _ m)) (e p (.head _))⟩

theorem strict_grows (op) : Grows (strict op) := by
  intro a b c d h k
  rcases h with rfl | rfl
  · exact .inl rfl
  · rcases k with rfl | rfl
    · cases a <;> exact .inl rfl
    · exact .inr rfl

theorem both_grows : Grows both := by
  intro a b c d h k
  rcases h with rfl | rfl <;> rcases k with rfl | rfl
  · exact .inl rfl
  · match b with
    | some (.bit false) => match c with
      | some (.bit true) | some (.bit false) | some (.int _) | some (.ratio _) | some (.word _)
      | some (.tuple _) | some (.set _) | none => exact .inr rfl
    | some (.bit true) | some (.int _) | some (.ratio _) | some (.word _) | some (.tuple _)
    | some (.set _) | none => exact .inl rfl
  · match a with
    | some (.bit false) => exact .inr rfl
    | some (.bit true) | some (.int _) | some (.ratio _) | some (.word _) | some (.tuple _)
    | some (.set _) | none => exact .inl rfl
  · exact .inr rfl

theorem either_grows : Grows either := by
  intro a b c d h k
  rcases h with rfl | rfl <;> rcases k with rfl | rfl
  · exact .inl rfl
  · match b with
    | some (.bit true) => match c with
      | some (.bit true) | some (.bit false) | some (.int _) | some (.ratio _) | some (.word _)
      | some (.tuple _) | some (.set _) | none => exact .inr rfl
    | some (.bit false) | some (.int _) | some (.ratio _) | some (.word _) | some (.tuple _)
    | some (.set _) | none => exact .inl rfl
  · match a with
    | some (.bit true) => exact .inr rfl
    | some (.bit false) | some (.int _) | some (.ratio _) | some (.word _) | some (.tuple _)
    | some (.set _) | none => exact .inl rfl
  · exact .inr rfl

theorem implies_grows : Grows fun a b => either (a.bind opposite) b := fun h k =>
  either_grows h.bind k

theorem select_steady : Steady select := by
  intro L g h
  match L, h with
  | [c, f, k], h =>
    cases h
    refine ⟨_, rfl, fun r => ⟨fun e => ?_, fun e => ?_⟩⟩ <;>
      have h1 := e _ (.head _) <;> have h2 := e _ (.tail _ (.head _)) <;>
        have h3 := e _ (.tail _ (.tail _ (.head _))) <;> dsimp only
    · rcases h1 with h1 | h1
      · rw [h1]; exact .inl rfl
      · rw [h1]; split
        · exact h2
        · exact h3
        · exact .inl rfl
    · rw [h1, h2, h3]

theorem guard_steady : Steady guard := by
  intro L g h
  match L, h with
  | [c, f], h =>
    cases h
    refine ⟨_, rfl, fun r => ⟨fun e => ?_, fun e => ?_⟩⟩ <;>
      have h1 := e _ (.head _) <;> have h2 := e _ (.tail _ (.head _)) <;> dsimp only
    · rcases h1 with h1 | h1
      · rw [h1]; exact .inl rfl
      · rw [h1]; split
        · exact h2
        · exact .inl rfl
    · rw [h1, h2]

theorem values_steady {r : Env} : (L : List (Fun × Fun)) →
    ((∀ p ∈ L, Below (p.1 r) (p.2 r)) →
        Below (values (L.map Prod.fst) r) (values (L.map Prod.snd) r)) ∧
      ((∀ p ∈ L, p.1 r = p.2 r) → values (L.map Prod.fst) r = values (L.map Prod.snd) r)
  | [] => ⟨fun _ => .inr rfl, fun _ => rfl⟩
  | p :: L => by
    have ih := values_steady (r := r) L
    refine ⟨fun e => ?_, fun e => ?_⟩
    · show Below ((p.1 r).bind _) ((p.2 r).bind _)
      rcases e p (.head _) with h | h
      · rw [h]; exact .inl rfl
      · rcases ih.1 fun q m => e q (.tail _ m) with k | k
        · rw [k]; cases p.1 r <;> exact .inl rfl
        · rw [h, k]; exact .inr rfl
    · show (p.1 r).bind _ = (p.2 r).bind _
      rw [e p (.head _), ih.2 fun q m => e q (.tail _ m)]

/-- A value that needs all parts. -/
theorem whole_steady {β : Type} (f : List Value → Option β) :
    Steady fun fs => some fun r => (values fs r).bind f := by
  intro L g h
  cases h
  exact ⟨_, rfl, fun r => ⟨fun e => ((values_steady L).1 e).bind,
    fun e => congrArg (·.bind f) ((values_steady L).2 e)⟩⟩

theorem checked_steady (f : List Value → Value) :
    Steady fun fs => some fun r => (values fs r).map f := by
  simpa only [Option.map_eq_bind] using whole_steady (some ∘ f)

theorem operators_steady {w : Nat} {op} (h : operators.lookup w = some op) : Steady op := by
  have all : ∀ p ∈ operators, Steady p.2 := by
    simp only [operators, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    any_goals exact unary_steady _
    any_goals exact binary_steady (strict_grows _)
    any_goals exact chain_steady (strict_grows _)
    · exact checked_steady _
    · exact chain_steady both_grows
    · exact chain_steady either_grows
    · exact binary_steady implies_grows
    · exact select_steady
    · exact guard_steady
  exact all _ (of_lookup h)

namespace Finding
variable {α β : Type}

theorem Right.at {g : Finding α} {f : Env → α} (h : g.Right f) {r : Env} {a : α}
    (e : g.at r = some a) : f r = a := by
  cases g with
  | sure g => cases h; exact Option.some.inj e
  | «open» g => exact h r a e

theorem sures_right : (L : List (Finding α × (Env → α))) → (∀ p ∈ L, p.1.Right p.2) →
    {fs : List (Env → α)} → sures (L.map Prod.fst) = some fs → fs = L.map Prod.snd
  | [], _, _, h => (Option.some.inj h).symm
  | (.sure g, f) :: L, all, _, h => by
    obtain ⟨gs, hg, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [sures_right L (fun p m => all p (.tail _ m)) hg, show g = f from all _ (.head _)]
    rfl

theorem lift_right {op : List Fun → Option (Env → Option β)} (steady : Steady op)
    (L : List (Finding (Option Value) × Fun)) (all : ∀ p ∈ L, p.1.Right p.2) {v}
    (h : lift op (L.map Prod.fst) = some v) : ∃ g, op (L.map Prod.snd) = some g ∧ v.Right g := by
  unfold lift at h
  split at h
  · next fs hs =>
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨g, sures_right L all hs ▸ hg, rfl⟩
  · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
    have e1 : ((L.map Prod.fst).map fun f r => (f.at r).getD none) =
        (L.map fun p => ((fun r => (p.1.at r).getD none : Fun), p.2)).map Prod.fst := by
      rw [List.map_map, List.map_map]; rfl
    have e2 : (L.map fun p => ((fun r => (p.1.at r).getD none : Fun), p.2)).map Prod.snd =
        L.map Prod.snd := by rw [List.map_map]; rfl
    rw [e1] at hg
    obtain ⟨k, hk, same⟩ := steady _ g hg
    refine ⟨k, e2 ▸ hk, fun r v e => ?_⟩
    dsimp only at e
    split at e
    · next x hx =>
      cases e
      refine ((same r).1 (List.forall_mem_map.mpr fun p m => ?_)).eq hx
      dsimp only
      cases e : p.1.at r with
      | none => exact .inl rfl
      | some a => exact .inr ((all p m).at e).symm
    · next hx =>
      split at e
      · next settled =>
        cases e
        refine ((same r).2 (List.forall_mem_map.mpr fun p m => ?_)).symm.trans hx
        dsimp only
        have := List.all_eq_true.mp settled _ (List.mem_map_of_mem m)
        obtain ⟨a, e⟩ := Option.isSome_iff_exists.mp this
        rw [e]
        exact ((all p m).at e).symm
      · nomatch e

theorem choose_right {c f g : Finding (Option Value)} {c' f' g' : Fun} (hc : c.Right c')
    (hf : f.Right f') (hg : g.Right g') : (choose c f g).Right fun r =>
      match c' r with
      | some (.bit true) => f' r
      | some (.bit false) => g' r
      | _ => none := by
  intro r v h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only
  rw [hc.at hb]
  match b, h with
  | some (.bit true), h => exact hf.at h
  | some (.bit false), h => exact hg.at h
  | some (.int _), h | some (.ratio _), h | some (.word _), h | some (.tuple _), h
  | some (.set _), h | none, h => exact Option.some.inj h

theorem apply_right {w : Nat} {op : List Fun → Option Fun} (ho : operators.lookup w = some op)
    (L : List (Finding (Option Value) × Fun)) (all : ∀ p ∈ L, p.1.Right p.2) {v}
    (h : apply w op (L.map Prod.fst) = some v) :
    ∃ g, op (L.map Prod.snd) = some g ∧ v.Right g := by
  have usual := lift_right (operators_steady ho) L all (v := v)
  unfold apply at h
  split at h
  · next e =>
    split at h
    · next hw =>
      subst hw
      cases ho
      cases h
      match L, e with
      | [c, f, g], e =>
        cases e
        exact ⟨_, rfl, choose_right (all _ (.head _)) (all _ (.tail _ (.head _)))
          (all _ (.tail _ (.tail _ (.head _))))⟩
    · exact usual (e ▸ h)
  · next e =>
    split at h
    · next hw =>
      subst hw
      cases ho
      cases h
      match L, e with
      | [c, f], e =>
        cases e
        refine ⟨_, rfl, fun r v h => ?_⟩
        rw [← choose_right (all _ (.head _)) (all _ (.tail _ (.head _)))
          (g := .sure fun _ => none) (g' := fun _ => none) rfl r v h]
        dsimp only
        split
        · next k => rw [k]
        · next k => split <;> simp_all
    · exact usual (e ▸ h)
  · exact usual h

end Finding

/-! ### Expressions that were read rightly -/

/-- What was read is right for the value `f` of an expression. -/
structure Look.Right (l : Look) (f : Fun) : Prop where
  value : l.value.Right f
  guess : l.guess.Sound f

theorem Look.constant_right (v : Value) : (Look.constant v).Right fun _ => some v :=
  ⟨rfl, fun _ _ _ _ => rfl⟩

theorem Look.about_right {names : List Nat} {f : Fun} {value : Finding (Option Value)} {G : Guess}
    (hv : value.Right f) (hg : G.Sound f) (dep : ∀ {a b}, Agree names a b → f a = f b) :
    (Look.about names value G).Right f := by
  refine ⟨hv, fun g r y h => ?_⟩
  show Estimate.Sound (Bool.rec (G g r) ((value.at r).rec .nothing Estimate.settled)
    (ready g.waiting names)) _ _
  cases e : ready g.waiting names with
  | false => exact hg g r y h
  | true =>
    dsimp only
    cases k : value.at r with
    | none => trivial
    | some v =>
      dsimp only
      rw [Estimate.settled_eq]
      exact (dep fun n hn => h.same n (ready_iff.mp e n hn)).trans (hv.at k)

theorem nothing_sound (f : Fun) : Guess.Sound (fun _ _ => .nothing) f := fun _ _ _ _ => trivial

/-- The same for a part of a rule. -/
structure Piece.Right (p : Piece) (f : Fun) : Prop where
  look : p.look.Right f
  depends : ∀ a b, Agree p.names a b → f a = f b

theorem Piece.Right.yes {p : Piece} {f : Fun} (h : p.Right f) :
    (p.look.true p.names).Right fun y => f y = some (.bit true) where
  depends a b e := by rw [h.depends a b e]
  holds r b e := by
    obtain ⟨v, k, rfl⟩ := Option.map_eq_some_iff.mp e
    rw [h.look.value.at k, yes_iff]
  claim g r y c k := Estimate.yes_holds (k ▸ h.look.guess g r y c)

theorem Piece.Right.other {p : Piece} {f : Fun} (h : p.Right f) :
    (p.look.other p.names).Right fun y => f y ≠ some (.bit true) where
  depends a b e := by rw [h.depends a b e]
  holds r b e := by
    obtain ⟨v, k, rfl⟩ := Option.map_eq_some_iff.mp e
    rw [h.look.value.at k, ne_eq, ← yes_iff]
    cases General.yes v <;> simp
  claim g r y c k := Estimate.other_holds (h.look.guess g r y c) k

/-! ### Searches that were read rightly -/

variable {L : List (Unknown × (Env → Value → Prop))} {M E : List (Piece × Fun)} {rule : Fun}

/-- The names and the values that they can have. -/
def ranges (L : List (Unknown × (Env → Value → Prop))) : List (Nat × (Env → Value → Prop)) :=
  L.map fun p => (p.1.name, p.2)

/-- What was read about a name is right for its domain `D`. In place of a range, the search can go
over all integers, with the ends of the range as a condition. -/
structure Unknown.Right (u : Unknown) (D : Env → Value → Prop) : Prop where
  item : u.item.Right (if u.limit.isSome then fun _ v => ∃ i : Int, v = .int i else D)
  within : ∀ c, u.within = some c → (c.Right fun y => ∃ v, y.lookup u.name = some v ∧ D y v) ∧
    ∀ r v, D r v → ∃ i : Int, v = .int i

namespace Unknown
variable {u : Unknown} {D : Env → Value → Prop}

theorem Right.plain (h : u.Right D) (e : u.pool.values.isSome = true) : u.item.Right D := by
  have k := h.item
  rwa [show u.limit = none from ite_eq_left e] at k

theorem limit_within {c : Clause} (e : u.limit = some c) : u.within = some c := by
  unfold limit at e
  split at e
  · nomatch e
  · exact e

end Unknown

/-- `seek`, with conditions that say what is meant. -/
theorem seek_right (hL : ∀ p ∈ L, p.1.Right p.2) (hM : ∀ p ∈ M, p.1.Right p.2)
    (hr : ∀ y, rule y = some (.bit true) ↔ ∀ p ∈ M, p.2 y = some (.bit true))
    {C : List (Clause × (Env → Prop))} (hC : ∀ p ∈ C, p.1.Right p.2)
    (nd : ((L.map Prod.fst).map Unknown.name).Nodup) (r : Env) :
    let s x := solutions (Row (ranges L)) rule r x ∧ ∀ p ∈ C, p.2 (x ++ r)
    let l := seek (L.map Prod.fst) (M.map Prod.fst) (C.map Prod.fst) r
    (∀ ys, allRows l = some ys → Listed ((L.map Prod.fst).map Unknown.name) s r ys) ∧
      ∀ b, anyRow l = some b → (b = true ↔ ∃ x, s x) := by
  intro s l
  let I := L.map fun p =>
    (p.1.item, if p.1.limit.isSome then fun _ v => ∃ i : Int, v = .int i else p.2)
  let W := L.filterMap fun p => p.1.limit.map fun c =>
    (c, fun y => ∃ v, y.lookup p.1.name = some v ∧ p.2 y v)
  let K := W ++ M.map (fun p => (p.1.look.true p.1.names, fun y => p.2 y = some (.bit true))) ++ C
  have e1 : I.map Prod.fst = (L.map Prod.fst).map Unknown.item := by
    rw [List.map_map, List.map_map]; rfl
  have e2 : K.map Prod.fst = (L.map Prod.fst).filterMap Unknown.limit ++
      (M.map Prod.fst).map (fun p => p.look.true p.names) ++ C.map Prod.fst := by
    rw [List.map_append, List.map_append, List.map_map, List.map_map, List.map_filterMap,
      List.filterMap_map]
    simp only [Option.map_map, Function.comp_def, Option.map_id']
  have wide (y : Env) : ((∀ p ∈ I, ∃ v, y.lookup p.1.name = some v ∧ p.2 y v) ∧ ∀ p ∈ W, p.2 y) ↔
      ∀ p ∈ L, ∃ v, y.lookup p.1.name = some v ∧ p.2 y v := by
    constructor
    · rintro ⟨h, k⟩ p m
      have h := h _ (List.mem_map_of_mem m)
      cases e : p.1.limit with
      | none => rw [e] at h; exact h
      | some c => exact k _ (List.mem_filterMap.mpr ⟨p, m, by rw [e]; rfl⟩)
    · intro h
      refine ⟨List.forall_mem_map.mpr fun p m => ?_, fun q m => ?_⟩
      · obtain ⟨v, hv, hd⟩ := h p m
        refine ⟨v, hv, ?_⟩
        dsimp only
        split
        · next e =>
          obtain ⟨c, e⟩ := Option.isSome_iff_exists.mp e
          exact ((hL p m).within c (Unknown.limit_within e)).2 y v hd
        · exact hd
      · obtain ⟨p, k, e⟩ := List.mem_filterMap.mp m
        obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp e
        exact h p k
  have names : (I.map Prod.fst).map Item.name = (L.map Prod.fst).map Unknown.name := by
    rw [e1, List.map_map]; rfl
  have nd1 : (I.map fun p => p.1.name).Nodup := by
    rw [← names, List.map_map] at nd; exact nd
  have nd2 : ((ranges L).map Prod.fst).Nodup := by
    rw [ranges, List.map_map]; rw [List.map_map] at nd; exact nd
  obtain ⟨D, P, found, hi, hp, solves⟩ := solve_right (I := I) (C := K)
    (List.forall_mem_map.mpr fun p m => (hL p m).item) (fun p m => by
      rcases List.mem_append.mp m with m | m
      · rcases List.mem_append.mp m with m | m
        · obtain ⟨q, k, e⟩ := List.mem_filterMap.mp m
          obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp e
          exact ((hL q k).within c (Unknown.limit_within hc)).1
        · obtain ⟨q, k, rfl⟩ := List.mem_map.mp m
          exact (hM q k).yes
      · exact hC p m) nd1 r
  have same (x : Env) : (named x = (I.map Prod.fst).map Item.name ∧
      Solves D P (I.map Prod.fst) (K.map Prod.fst) (x ++ r)) ↔ s x := by
    rw [solves, names]
    show _ ↔ (Row (ranges L) (x ++ r) x ∧ rule (x ++ r) = some (.bit true)) ∧ _
    rw [row_lookup nd2, hr, List.forall_mem_append, List.forall_mem_append, List.map_map,
      show (∀ d ∈ ranges L, ∃ v, (x ++ r).lookup d.1 = some v ∧ d.2 (x ++ r) v) ↔ _ from
        List.forall_mem_map.trans (wide (x ++ r)).symm,
      show (∀ p ∈ M.map _, _) ↔ _ from List.forall_mem_map, ranges, List.map_map]
    exact ⟨fun ⟨a, b, ⟨w, c⟩, d⟩ => ⟨⟨⟨a, b, w⟩, c⟩, d⟩,
      fun ⟨⟨⟨a, b, w⟩, c⟩, d⟩ => ⟨a, b, ⟨w, c⟩, d⟩⟩
  rw [← funext fun x => propext (same x)]
  have hl : l = solve (I.map Prod.fst) (K.map Prod.fst) r := by rw [e1, e2]; rfl
  rw [hl, ← names]
  refine ⟨fun ys h => ?_, fun b h => found.any hi hp h⟩
  obtain ⟨closed, rfl⟩ := allRows_some h
  exact found.listed (names ▸ nd) hi hp closed

theorem plain_right : (L : List (Unknown × (Env → Value → Prop))) →
    (∀ p ∈ L, p.1.Right p.2) → {cs : List Choice} → plain (L.map Prod.fst) = some cs →
    cs.map Choice.domain = ranges L ∧ cs.map Choice.name = (L.map Prod.fst).map Unknown.name ∧
      ∀ c ∈ cs, c.Sound
  | [], _, _, h => by cases h; exact ⟨rfl, rfl, List.forall_mem_nil _⟩
  | (u, D) :: L, hL, _, h => by
    rw [List.map_cons, plain] at h
    split at h
    · next vs e =>
      obtain ⟨cs, hc, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h1, h2, h3⟩ := plain_right L (fun p m => hL p (.tail _ m)) hc
      have right := (hL _ (.head _)).plain (by rw [e]; rfl)
      have mem (r : Env) := right.listed (fun r => some (vs r))
        (by show u.pool.values.map Finding.at = _; rw [e]; rfl) r (vs r) rfl
      refine ⟨?_, by rw [List.map_cons, h2]; rfl, List.forall_mem_cons.mpr
        ⟨⟨fun a b k v => ?_, fun r => (mem r).1⟩, h3⟩⟩
      · rw [List.map_cons, h1]
        exact congrArg (fun D => (u.name, D) :: ranges L) (funext fun r => funext fun v =>
          propext ((mem r).2 v))
      · rw [(mem a).2 v, (mem b).2 v, right.depends a b k]
    · nomatch h

theorem plainParts_right : (M : List (Piece × Fun)) → (∀ p ∈ M, p.1.Right p.2) →
    {ps : List Part} → plainParts (M.map Prod.fst) = some ps → ps = M.map fun p => ⟨p.1.names, p.2⟩
  | [], _, _, h => (Option.some.inj h).symm
  | (p, f) :: M, hM, _, h => by
    rw [List.map_cons, plainParts] at h
    split at h
    · next g e =>
      obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
      have : g = f := by
        have := (hM _ (.head _)).look.value
        rw [e] at this
        exact this
      rw [plainParts_right M (fun p m => hM p (.tail _ m)) hp, this]
      rfl
    · nomatch h

theorem direct_right (hL : ∀ p ∈ L, p.1.Right p.2) (hM : ∀ p ∈ M, p.1.Right p.2)
    (hr : ∀ y, rule y = some (.bit true) ↔ ∀ p ∈ M, p.2 y = some (.bit true))
    (nd : ((L.map Prod.fst).map Unknown.name).Nodup) {find : Env → List Env}
    (h : direct (L.map Prod.fst) (M.map Prod.fst) = some find) (r : Env) :
    Listed ((L.map Prod.fst).map Unknown.name) (solutions (Row (ranges L)) rule r) r (find r) := by
  unfold direct at h
  split at h
  · next cs ps hc hp =>
    obtain ⟨h1, h2, h3⟩ := plain_right L hL hc
    cases plainParts_right M hM hp
    have := search_listed h h3 (List.forall_mem_map.mpr fun p m => (hM p m).depends) (h2 ▸ nd) r
    rw [h1, h2] at this
    have e : solutions (Row (ranges L)) rule r = fun x => Row (ranges L) (x ++ r) x ∧
        ∀ p ∈ M.map (fun p => (⟨p.1.names, p.2⟩ : Part)), p.value (x ++ r) = some (.bit true) := by
      funext x
      exact propext (and_congr_right fun _ => by rw [hr, List.forall_mem_map])
    rw [e]
    exact this
  · nomatch h

theorem observe_right {α : Type} {e : Finding (Option α)} {f : Env → Option α} (h : e.Right f)
    {ys : List Env} {vs : List (Option α)} (k : observe e ys = some vs) : vs = ys.map f := by
  unfold observe at k
  split at k
  · next all =>
    cases k
    refine List.map_congr_left fun y hy => ?_
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all y hy)
    rw [hv, h.at hv]
    rfl
  · nomatch k

theorem and_nothing {p : Prop} {C : Clause × (Env → Prop) → Prop} :
    (p ∧ ∀ q ∈ ([] : List (Clause × (Env → Prop))), C q) ↔ p :=
  ⟨And.left, fun h => ⟨h, List.forall_mem_nil _⟩⟩

theorem assemble_right (hL : ∀ p ∈ L, p.1.Right p.2) (hM : ∀ p ∈ M, p.1.Right p.2)
    (hE : ∀ p ∈ E, p.1.Right p.2)
    (hr : ∀ y, rule y = some (.bit true) ↔ ∀ p ∈ M, p.2 y = some (.bit true))
    (nd : ((L.map Prod.fst).map Unknown.name).Nodup) {v : Finding (Option Value)}
    (h : assemble (L.map Prod.fst) (M.map Prod.fst) (E.map Prod.fst) = some v) :
    v.Right fun r => the (Gathered (solutions (Row (ranges L)) rule r) fun x =>
      tuple (E.map Prod.snd) (x ++ r)) := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨f, hf, right⟩ := Finding.lift_right (whole_steady Members.parts)
    (E.map fun p => (p.1.look.value, p.2)) (List.forall_mem_map.mpr fun p m => (hE p m).look.value)
    (v := e) (by rw [List.map_map] at he ⊢; exact he)
  have ef : f = tuple (E.map Prod.snd) := by
    cases hf
    rw [List.map_map, funext Members.parts_eq]
    rfl
  subst ef
  have same (a b : Env) (k : ∀ n, a.lookup n = b.lookup n) :
      tuple (E.map Prod.snd) a = tuple (E.map Prod.snd) b :=
    congrArg (·.bind fun vs => vs.mapM Value.atom) (values_agree _
      (List.forall_mem_map.mpr fun p m => (hE p m).depends a b fun n _ => k n))
  have found {r : Env} {ys : List Env}
      (listed : Listed ((L.map Prod.fst).map Unknown.name) (solutions (Row (ranges L)) rule r) r
        ys) : the (Gathered (solutions (Row (ranges L)) rule r) fun x =>
          tuple (E.map Prod.snd) (x ++ r)) = Members.gathered (ys.map (tuple (E.map Prod.snd))) :=
    (Members.gathered_listed ⟨listed.once, listed.mem⟩).trans
      (congrArg Members.gathered (listed.observe same))
  split
  · next find e hf =>
    cases right
    exact funext fun r => (found (direct_right hL hM hr nd hf r)).symm
  · intro r a k
    obtain ⟨ys, hy, k⟩ := Option.bind_eq_some_iff.mp k
    obtain ⟨vs, hv, rfl⟩ := Option.map_eq_some_iff.mp k
    have := seek_right hL hM hr (C := []) (List.forall_mem_nil _) nd r
    simp only [and_nothing] at this
    rw [observe_right right hv]
    exact found (this.1 ys hy)

theorem reckon_right (hL : ∀ p ∈ L, p.1.Right p.2) (hM : ∀ p ∈ M, p.1.Right p.2)
    (hE : ∀ p ∈ E, p.1.Right p.2)
    (hr : ∀ y, rule y = some (.bit true) ↔ ∀ p ∈ M, p.2 y = some (.bit true)) {w : Nat}
    {v : Finding (Option Value)}
    (h : reckon w (L.map Prod.fst) (M.map Prod.fst) (E.map Prod.fst) = some v) :
    ∃ f, ask w (Row (ranges L)) (rule :: E.map Prod.snd) = some f ∧ v.Right f := by
  unfold reckon at h
  split at h
  · next nd =>
    split at h
    · next hw =>
      subst hw
      split at h
      · contradiction
      · match E, hE, h with
        | [], _, _ => contradiction
        | p :: E, hE, h => exact ⟨_, rfl, assemble_right hL hM hE hr nd h⟩
    · next hw =>
    have seeks (r : Env) := by
      have := seek_right hL hM hr (C := []) (List.forall_mem_nil _) nd r
      simp only [and_nothing] at this
      exact this
    have same {e : Piece × Fun} (h : e.1.Right e.2) (a b : Env)
      (k : ∀ n, a.lookup n = b.lookup n) : e.2 a = e.2 b := h.depends a b fun n _ => k n
    split at h
    · next find hf hs =>
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨c, hc, eq⟩ := counted hg
      rw [List.map_map] at hs
      match E, hs with
      | [], _ =>
        exact ⟨_, by rw [List.map_nil, ask, hc]; rfl, (funext fun r =>
          (eq _ _ _ _ (direct_right hL hM hr nd hf r)).symm : _ = _)⟩
      | (⟨_, ⟨.sure _, _⟩⟩, _) :: E, hs =>
        obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp hs
        nomatch e
    · next find e hf hs =>
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨c, hc, eq⟩ := observed hg
      have hs' : Finding.sures ((E.map fun p => (p.1.look.value, p.2)).map Prod.fst) =
          some [e] := by
        rw [List.map_map] at hs ⊢; exact hs
      have := Finding.sures_right _ (List.forall_mem_map.mpr fun p m => (hE p m).look.value) hs'
      rw [List.map_map] at this
      match E, hE, this with
      | [p], hE, this =>
        cases this
        refine ⟨_, by rw [List.map_cons, List.map_nil, ask, ite_eq_right hw, hc]; rfl,
          (funext fun r => ?_ : _ = _)⟩
        have listed := direct_right hL hM hr nd hf r
        exact ((eq _ _ _ ⟨listed.once, listed.mem⟩).trans
          (congrArg g (listed.observe (same (hE p (.head _)))))).symm
    · revert h
      match E, hE with
      | [], _ =>
        intro h
        rw [List.map_nil] at h
        dsimp only at h
        split at h
        · next hw =>
          subst hw
          cases h
          refine ⟨_, rfl, fun r a k => ?_⟩
          obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp k
          exact congrArg (some ∘ Value.bit) (decided ((seeks r).2 b hb).symm)
        · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨c, hc, eq⟩ := counted hg
          refine ⟨_, by rw [List.map_nil, ask, hc]; rfl, fun r a k => ?_⟩
          obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp k
          exact eq _ _ _ _ ((seeks r).1 ys hy)
      | [p], hE =>
        intro h
        rw [List.map_cons, List.map_nil] at h
        dsimp only at h
        have hp := hE p (.head _)
        split at h
        · next hw =>
          subst hw
          cases h
          refine ⟨_, rfl, fun r a k => ?_⟩
          obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp k
          have := (seek_right hL hM hr (C := [(p.1.look.other p.1.names,
            fun y => p.2 y ≠ some (.bit true))]) (List.forall_mem_singleton.mpr hp.other) nd
              r).2 b hb
          simp only [List.forall_mem_singleton] at this
          refine congrArg (some ∘ Value.bit) (decided ?_)
          rw [Bool.not_eq_true', ← Bool.not_eq_true, this]
          exact ⟨fun h ⟨x, hx, ne⟩ => ne (h x hx), fun h x hx => Classical.byContradiction fun ne =>
            h ⟨x, hx, ne⟩⟩
        · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨c, hc, eq⟩ := observed hg
          refine ⟨_, by rw [List.map_cons, List.map_nil, ask, ite_eq_right hw, hc]; rfl,
            fun r a k => ?_⟩
          obtain ⟨ys, hy, k⟩ := Option.bind_eq_some_iff.mp k
          obtain ⟨vs, hv, rfl⟩ := Option.map_eq_some_iff.mp k
          have listed := (seeks r).1 ys hy
          rw [observe_right hp.look.value hv, ← listed.observe (same hp)]
          exact eq _ _ _ ⟨listed.once, listed.mem⟩
      | _ :: _ :: _, _ => exact nofun
  · nomatch h

namespace Finding
variable {α β : Type}

theorem right_of {g : Finding α} {f : Env → α} (h : ∀ r a, g.at r = some a → f r = a) :
    g.Right f := by
  cases g with
  | sure g => exact funext fun r => (h r _ rfl).symm
  | «open» g => exact h

theorem at_map (g : Finding α) (k : α → β) (r : Env) : (g.map k).at r = (g.at r).map k := by
  cases g <;> rfl

end Finding

/-! ### The parts of an operator -/

theorem all_right : (L : List (Look × Fun)) → (∀ p ∈ L, p.1.Right p.2) →
    Guess.All (L.map fun p => p.1.guess) (L.map Prod.snd)
  | [], _ => trivial
  | _ :: L, h => ⟨(h _ (.head _)).guess, all_right L fun p m => h p (.tail _ m)⟩

variable {library : Tools}

/-- What is known about the expressions in a list, side by side with them. -/
theorem zip_right : (xs : Items) → (L : List (Look × Fun)) →
    terms (families library) xs = some (L.map Prod.snd) →
    (∀ y, ((elements xs).zip (L.map fun p => p.1.guess)).map (fun p =>
      (term (families library) p.1).bind fun f => f y) = L.map fun p => p.2 y) ∧
    ∀ p ∈ (elements xs).zip (L.map fun p => p.1.guess), ∃ q ∈ L, p.2 = q.1.guess ∧
      term (families library) p.1 = some q.2
  | .nil, [], _ => ⟨fun _ => rfl, nofun⟩
  | .nil, _ :: _, h => by rw [terms] at h; nomatch h
  | .cons x xs, [], h => by
    rw [terms] at h
    obtain ⟨f, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fs, -, h⟩ := Option.map_eq_some_iff.mp h
    nomatch h
  | .cons x xs, p :: L, h => by
    rw [terms] at h
    obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fs, hfs, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    obtain ⟨h1, h2⟩ := zip_right xs L hfs
    refine ⟨fun y => ?_, List.forall_mem_cons.mpr ⟨⟨p, .head _, rfl, hf⟩, fun q m => ?_⟩⟩
    · exact congr (congrArg List.cons (by dsimp only; rw [hf]; rfl)) (h1 y)
    · obtain ⟨q, m, e⟩ := h2 q m
      exact ⟨q, .tail _ m, e⟩

theorem fold_at (op : Option Value → Option Value → Option Value) (y : Env) : (fs : List Fun) →
    (f : Fun) → fs.foldl (fun f g r => op (f r) (g r)) f y = (fs.map fun f => f y).foldl op (f y)
  | [], _ => rfl
  | g :: fs, f => fold_at op y fs fun r => op (f r) (g r)

/-- What is known about an operator is right if this is so for its parts. -/
theorem guess_right {w : Nat} {op} (ho : operators.lookup w = some op) {xs : Items}
    {L : List (Look × Fun)} (hL : ∀ p ∈ L, p.1.Right p.2)
    (hx : terms (families library) xs = some (L.map Prod.snd)) {f : Fun}
    (hf : op (L.map Prod.snd) = some f) :
    (guess w (elements xs) (L.map fun p => p.1.guess)).Sound f := by
  unfold guess
  split
  · next hw =>
    subst hw
    cases (Option.some.inj ho)
    intro g r y c
    obtain ⟨h1, h2⟩ := zip_right xs L hx
    let value (d : Data) : Option Value := (term (families library) d).bind fun f => f y
    obtain ⟨s1, s2, s3⟩ := Guess.powers_spec value
      ((elements xs).zip (L.map fun p => p.1.guess))
    have nonempty : (elements xs).zip (L.map fun p => p.1.guess) ≠ [] := by
      intro e
      have := h1 y
      rw [e] at this
      match L, hf, this with
      | [], hf, _ => nomatch hf
      | _ :: _, _, this => nomatch this
    have e : f y = Guess.weigh value (powers ((elements xs).zip (L.map fun p => p.1.guess))) := by
      rw [s1, h1 y]
      match L, hf with
      | p :: q :: L, hf =>
        cases hf
        rw [fold_at, Guess.fold_multiply]
        simp [Function.comp_def]
    rw [e]
    refine Guess.product_sound value _ (fun e => nonempty (s2 e)) fun p m => ⟨(s3 p m).1, ?_⟩
    obtain ⟨q, mq, e1, e2⟩ := h2 _ (s3 p m).2
    show (p.2.1 g r).Sound ((term (families library) p.1).bind fun f => f y) y
    rw [show p.2.1 = _ from e1, show term (families library) p.1 = _ from e2]
    exact (hL q mq).guess g r y c
  · cases e : bounders.lookup w with
    | none => exact nothing_sound f
    | some B =>
      cases k : B (L.map fun p => p.1.guess) with
      | none => simp only [Option.bind_some, k]; exact nothing_sound f
      | some G =>
        simp only [Option.bind_some, k]
        exact Guess.bounders_fit e ho _ _ G f (all_right L hL) k hf

/-- The values of some expressions and of a last one. -/
theorem values_last {f : Fun} {r : Env} : (fs : List Fun) → {vs : List Value} →
    values (fs ++ [f]) r = some vs → ∃ us v, vs = us ++ [v] ∧ values fs r = some us ∧ f r = some v
  | [], vs, h => by
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨[], v, rfl, rfl, hv⟩
  | k :: fs, vs, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ws, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨us, v, rfl, h, hv⟩ := values_last fs hw
    exact ⟨u :: us, v, rfl, by rw [values, hu, h]; rfl, hv⟩

/-- If `["in", x, …, S]` is true, the parts are a member of the value of `S`. -/
theorem in_true {op} (h : Members.operators.lookup w!"in" = some op) {fs : List Fun} {f : Fun}
    {y : Env} (yes : (values (fs ++ [f]) y).bind op = some (.bit true)) :
    ∃ m s, values fs y = some (m.map Atom.value) ∧ f y = some (.set s) ∧ m ∈ s := by
  obtain ⟨vs, hv, e⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨p, hp, same⟩ := Members.operators_right h
  cases Option.some.inj hp
  obtain ⟨m, s, rfl, hm⟩ := the_some ((same vs).trans e)
  obtain ⟨us, v, e, hu, hs⟩ := values_last _ hv
  obtain ⟨rfl, last⟩ := List.append_inj' e rfl
  cases last
  exact ⟨m, s, hu, hs, of_decide_eq_true (Value.bit.inj hm).symm⟩

theorem cut_right {α β : Type} (f : α → β) : (x : α) → (l : List α) →
    ∃ k y, x :: l = k ++ [y] ∧ cut (f x) (l.map f) = (k.map f, f y)
  | x, [] => ⟨[], x, rfl, rfl⟩
  | x, y :: l =>
    have ⟨k, z, e, h⟩ := cut_right f y l
    ⟨x :: k, z, congrArg _ e, by rw [List.map_cons, cut, h, List.map_cons]⟩

theorem members_known : {e : Estimate} → {s : List Tuple} → members e = some s →
    e = .known (some (.set s))
  | .known (some (.set _)), _, h => by cases h; rfl

theorem limits_right {w : Nat} {op} (h : Members.operators.lookup w = some op) :
    {L : List (Look × Fun)} → (∀ p ∈ L, p.1.Right p.2) →
    (limits w (L.map fun p => p.1.guess)).Sound fun r => (values (L.map Prod.snd) r).bind op
  | [], _, _, _, _, _ => trivial
  | p :: L, hL, g, r, y, c => by
    rw [List.map_cons, limits]
    split
    · next hw =>
      subst hw
      -- The last part has the known value, and the others are the parts of a member.
      obtain ⟨K, q, e, front⟩ := cut_right (fun p : Look × Fun => p.1.guess) p L
      rw [e, front]
      rw [e] at hL
      have known : (q.1.guess g r).Sound (q.2 y) y := (hL q (by simp)).guess g r y c
      have member {s} (hs : members (q.1.guess g r) = some s)
          (yes : (values ((K ++ [q]).map Prod.snd) y).bind op = some (.bit true)) :
          ∃ m ∈ s, values (K.map Prod.snd) y = some (m.map Atom.value) := by
        rw [members_known hs] at known
        rw [List.map_append] at yes
        obtain ⟨m, t, hm, ht, mem⟩ := in_true h yes
        cases (ht.symm.trans known : some (Value.set t) = some (.set s))
        exact ⟨m, mem, hm⟩
      split
      · trivial
      · next hs =>
        exact ⟨fun yes => (nomatch member hs yes), fun _ => Claim.any_holds,
          fun _ => Claim.any_holds⟩
      · next hs =>
        refine ⟨fun yes => ?_, fun _ => Claim.any_holds, fun _ => Claim.any_holds⟩
        obtain ⟨m, mem, hm⟩ := member hs yes
        exact Guess.among_holds c _ _ (all_right K fun p m => hL p (List.mem_append_left _ m)) _ _
          (List.mem_map.mpr ⟨m, mem, rfl⟩) hm
    · trivial

/-! ### Families -/

theorem supplied_right {read : Items → Option Reading.Values} {xs : Items}
    {vs : Finding (List Value)}
    (h : supplied read xs = some vs) : ∃ g, results read xs = some g ∧ ∀ r us, vs.at r = some us →
      (g r = some us ∨ g r = none ∧ us = []) ∧ ∀ v ∈ us, ∃ q, v = .number q := by
  have numbers (ws : Reading.Values) : ∀ v ∈ ws.filterMap (fun q => q.map Value.number),
      ∃ q, v = .number q := fun v m => by
    obtain ⟨q, -, e⟩ := List.mem_filterMap.mp m
    obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨q, rfl⟩
  unfold supplied at h
  unfold results
  dsimp only at h ⊢
  split at h
  · next e =>
    obtain ⟨ws, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [e, hw]
    refine ⟨_, rfl, fun r us k => ?_⟩
    cases k
    exact ⟨.inl rfl, numbers ws⟩
  · next ne =>
    cases h
    split
    · next e => exact absurd e ne
    · refine ⟨_, rfl, fun r us k => ?_⟩
      change (match fills r xs with
        | some ys => (read ys).map _
        | none => some []) = some us at k
      split at k
      · next ys e =>
        obtain ⟨ws, hw, rfl⟩ := Option.map_eq_some_iff.mp k
        rw [e, Option.bind_some, hw]
        exact ⟨.inl rfl, numbers ws⟩
      · next e =>
        cases k
        rw [e]
        exact ⟨.inr ⟨rfl, rfl⟩, nofun⟩

/-! ### Operations -/

theorem compute_simple {w : Nat} {x : Data} {xs : Items} (hx : ∀ ds, x ≠ .object ds) :
    compute library w (.cons x xs) =
      if w = w!"table" then
        match (generalizing := false) x, xs with
        | .list es, .cons (.list rs) .nil =>
          (runs library es).bind fun fs => (rows rs).bind fun rs =>
          (Finding.lift (fun fs => some (Members.table fs rs)) (fs.map Look.value)).map fun v =>
            .about (mentioned es) v (.table rs (fs.map Look.guess))
        | _, _ => none
      else
        match operators.lookup w with
        | some op => (run library x).bind fun f => (runs library xs).bind fun fs =>
          (Finding.apply w (Members.quick w op) ((f :: fs).map Look.value)).map fun v =>
            .about (mentioned (.cons x xs)) v
              (guess w (x :: elements xs) ((f :: fs).map Look.guess))
        | none =>
          match Members.operators.lookup w with
          | some op => (run library x).bind fun f => (runs library xs).bind fun fs =>
            (Finding.lift (fun fs => some fun r => (values fs r).bind op)
              ((f :: fs).map Look.value)).map fun v =>
                .about (mentioned (.cons x xs)) v (limits w ((f :: fs).map Look.guess))
          | none => (solver library w).bind fun f => (supplied f.run (.cons x xs)).map fun vs =>
            .about (mentioned (.cons x xs)) (vs.map only) fun _ _ => .nothing := by
  cases x with
  | object ds => exact absurd rfl (hx ds)
  | _ => rw [compute.eq_def]; rfl

theorem operation_simple {library : List Family} {w : Nat} {x : Data} {xs : Items}
    (hx : ∀ ds, x ≠ .object ds) : operation library w (.cons x xs) =
      if w = w!"table" then
        match (generalizing := false) x, xs with
        | .list es, .cons (.list rs) .nil =>
          (terms library es).bind fun fs => (rows rs).map fun rs =>
            table fs rs
        | _, _ => none
      else
        match operators.lookup w, relations.lookup w with
        | some op, _ => (term library x).bind fun f =>
          (terms library xs).bind fun fs => op (f :: fs)
        | none, some p => (term library x).bind fun f => (terms library xs).map fun fs r =>
          (values (f :: fs) r).bind fun vs => the (p vs)
        | none, none => (family library w).bind fun f =>
          (results f.read (.cons x xs)).map fun vs r => (vs r).bind only := by
  cases x with
  | object ds => exact absurd rfl (hx ds)
  | _ => rw [operation.eq_def]; rfl

/-- The operations whose first argument does not declare names. -/
theorem simple_right {w : Nat} (x : Data) {xs : Items} {l : Look}
    (h : compute library w (.cons x xs) = some l) (hx : ∀ ds, x ≠ .object ds)
    (one : ∀ {l}, run library x = some l → ∃ f, term (families library) x = some f ∧ l.Right f)
    (many : ∀ {ls}, runs library xs = some ls → ∃ L : List (Look × Fun), ls = L.map Prod.fst ∧
      terms (families library) xs = some (L.map Prod.snd) ∧ ∀ p ∈ L, p.1.Right p.2)
    (row : ∀ es, x = .list es → ∀ {ls}, runs library es = some ls → ∃ L : List (Look × Fun),
      ls = L.map Prod.fst ∧ terms (families library) es = some (L.map Prod.snd) ∧
        ∀ p ∈ L, p.1.Right p.2) :
    ∃ f, operation (families library) w (.cons x xs) = some f ∧ l.Right f := by
  rw [compute_simple hx] at h
  split at h
  · next hw =>
    split at h
    · next es rs =>
      obtain ⟨ls, hl, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rs, hrs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [Members.table_eq] at hv
      obtain ⟨L, rfl, ht, hL⟩ := row _ rfl hl
      obtain ⟨f, hf, right⟩ := Finding.lift_right (op := fun fs => some (table fs rs))
        (checked_steady _) (L.map fun p => (p.1.value, p.2))
        (List.forall_mem_map.mpr fun p m => (hL p m).value) (v := v)
        (by rw [List.map_map] at hv ⊢; exact hv)
      rw [List.map_map] at hf
      cases hf
      refine ⟨_, by rw [operation_simple hx, ite_eq_left hw]; simp only [ht, hrs]; rfl,
        Look.about_right right ?_ fun k => table_agree rs (terms_agree es ht k)⟩
      rw [List.map_map]
      exact Guess.table_sound (all_right L hL) rs
    · contradiction
  · next hw =>
    have finish {v G f} (e : operation (families library) w (.cons x xs) = some f)
        (right : v.Right f) (sound : Guess.Sound G f) :
        ∃ f, operation (families library) w (.cons x xs) = some f ∧
          (Look.about (mentioned (.cons x xs)) v G).Right f :=
      ⟨f, e, Look.about_right right sound (mentionedBy_plain hx ▸ operation_agree w _ e)⟩
    split at h
    · next op ho =>
      rw [Members.quick_eq ho] at h
      obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ls, hls, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨f, hf, hr⟩ := one hl
      obtain ⟨L, rfl, ht, hL⟩ := many hls
      have hL : ∀ p ∈ (l, f) :: L, p.1.Right p.2 := List.forall_mem_cons.mpr ⟨hr, hL⟩
      obtain ⟨g, hg, right⟩ := Finding.apply_right ho
        (((l, f) :: L).map fun p => (p.1.value, p.2))
        (List.forall_mem_map.mpr fun p m => (hL p m).value) (v := v)
        (by rw [List.map_map]; rw [← List.map_cons (f := Prod.fst) (a := (l, f)),
              List.map_map] at hv; exact hv)
      rw [List.map_map] at hg
      have hg : op (((l, f) :: L).map Prod.snd) = some g := hg
      refine finish (f := g) ?_ right ?_
      · rw [operation_simple hx, ite_eq_right hw]
        simp only [ho, hf, ht]
        exact hg
      · have := guess_right ho (xs := .cons x xs) hL (by rw [terms, hf, ht]; rfl) hg
        rw [← List.map_cons (f := Prod.fst) (a := (l, f)), List.map_map]
        exact this
    · next ho =>
      split at h
      · next op hs =>
        obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨ls, hls, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨f, hf, hr⟩ := one hl
        obtain ⟨L, rfl, ht, hL⟩ := many hls
        have hL : ∀ p ∈ (l, f) :: L, p.1.Right p.2 := List.forall_mem_cons.mpr ⟨hr, hL⟩
        obtain ⟨p, hp, same⟩ := Members.operators_right hs
        obtain ⟨g, hg, right⟩ := Finding.lift_right (whole_steady op)
          (((l, f) :: L).map fun p => (p.1.value, p.2))
          (List.forall_mem_map.mpr fun p m => (hL p m).value) (v := v)
          (by rw [List.map_map]; rw [← List.map_cons (f := Prod.fst) (a := (l, f)),
                List.map_map] at hv; exact hv)
        rw [List.map_map] at hg
        cases hg
        refine finish ?_ right ?_
        · rw [operation_simple hx, ite_eq_right hw]
          simp only [ho, hp, hf, ht, same]
          rfl
        · rw [← List.map_cons (f := Prod.fst) (a := (l, f)), List.map_map]
          exact limits_right hs hL
      · next hs =>
        obtain ⟨F, hF, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨vs, hv, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨g, hg, k⟩ := supplied_right hv
        refine finish (f := fun r => (g r).bind only) ?_ (Finding.right_of fun r v e => ?_)
          (nothing_sound _)
        · rw [operation_simple hx, ite_eq_right hw]
          simp only [ho, Members.operators_none hs, family_solver, hF, Option.map_some,
            Option.bind_some, F.exact, hg]
        · rw [Finding.at_map] at e
          obtain ⟨us, hu, rfl⟩ := Option.map_eq_some_iff.mp e
          rcases (k r us hu).1 with e' | ⟨e', rfl⟩ <;> rw [e'] <;> rfl

/-! ### Domains -/

theorem mem_upward {v : Value} : (n : Nat) → (l : Int) →
    (v ∈ upward n l ↔ ∃ i, v = .int i ∧ l ≤ i ∧ i < l + n)
  | 0, l => by simp only [upward, List.not_mem_nil, false_iff]; rintro ⟨i, -, _, _⟩; omega
  | n + 1, l => by
    rw [upward, integer_eq, List.mem_cons, mem_upward n (l + 1)]
    constructor
    · rintro (rfl | ⟨i, rfl, _, _⟩)
      · exact ⟨l, rfl, by omega, by omega⟩
      · exact ⟨i, rfl, by omega, by omega⟩
    · rintro ⟨i, rfl, _, _⟩
      by_cases e : i = l
      · exact .inl (congrArg _ e)
      · exact .inr ⟨i, rfl, by omega, by omega⟩

theorem nodup_upward : (n : Nat) → (l : Int) → (upward n l).Nodup
  | 0, _ => .nil
  | n + 1, l => by
    rw [upward, integer_eq, List.nodup_cons, mem_upward]
    refine ⟨?_, nodup_upward n (l + 1)⟩
    rintro ⟨i, e, _, _⟩
    have := Value.int.inj e
    omega

theorem mem_ints {l h : Int} {v : Value} : v ∈ ints l h ↔ ∃ i, v = .int i ∧ l ≤ i ∧ i ≤ h := by
  rw [ints, mem_upward]
  constructor
  · rintro ⟨i, rfl, _, _⟩; exact ⟨i, rfl, by omega, by omega⟩
  · rintro ⟨i, rfl, _, _⟩; exact ⟨i, rfl, by omega, by omega⟩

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
  · exact nodup_upward _ _
  · exact .nil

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

/-- What a domain needs so that a search can use it. -/
def Pool.Right (p : Pool) (ns : List Nat) (D : Env → Value → Prop) : Prop :=
  ∀ n, (Unknown.mk n ns p).Right D

/-- A domain without ends. -/
theorem Pool.right_of {p : Pool} {ns : List Nat} {D : Env → Value → Prop} (e : p.ends = none)
    (h : ∀ n, (Unknown.mk n ns p).item.Right D) : p.Right ns D := fun n => by
  have no : (Unknown.mk n ns p).within = none := by unfold Unknown.within; rw [e]; rfl
  have limit : (Unknown.mk n ns p).limit = none := by unfold Unknown.limit; rw [no]; split <;> rfl
  exact ⟨by rw [limit]; exact h n, by rw [no]; nofun⟩

theorem integers_right (ns : List Nat) :
    Pool.Right { values := none, start := some ⟨none, none, true⟩ } ns
      fun _ v => ∃ i : Int, v = .int i := Pool.right_of rfl fun _ => {
  depends _ _ _ := rfl
  listed := nofun
  start := by
    rintro _ ⟨⟩ r _ ⟨i, rfl⟩
    exact ⟨i, (number_int i).symm, nofun, nofun, fun _ => ⟨i, rfl⟩⟩
  claim := nofun
  guess := nofun
  endless _ := ⟨_, rfl, fun _ _ => Iff.rfl⟩ }

theorem rationals_right (ns : List Nat) :
    Pool.Right { values := none, start := some .everything } ns
      fun _ v => ∃ q : Rat, v = .number q := Pool.right_of rfl fun _ => {
  depends _ _ _ := rfl
  listed := nofun
  start := by
    rintro _ ⟨⟩ r _ ⟨q, rfl⟩
    exact ⟨q, rfl, .everything⟩
  claim := nofun
  guess := nofun
  endless _ := ⟨_, rfl, fun _ _ => Iff.rfl⟩ }

/-- A domain with a list of values. -/
theorem listed_right {ns : List Nat} {D : Env → Value → Prop} {f : Finding (List Value)}
    {G : Option Guess} (depends : ∀ {a b}, Agree ns a b → D a = D b)
    (h : ∀ r vs, f.at r = some vs → vs.Nodup ∧ ∀ v, v ∈ vs ↔ D r v)
    (known : ∀ F, G = some F → ∀ g r y, Completes g r y → ∀ v, D y v →
      (F g r).Sound (some v) y) :
    Pool.Right { values := some f, guess := G } ns D := Pool.right_of rfl fun _ => {
  depends _ _ := depends
  listed := by rintro _ ⟨⟩; exact h
  start := nofun
  claim := nofun
  guess := fun F e g r y c ⟨v, hv, hd⟩ => hv ▸ known F e g r y c v hd
  endless := nofun }

theorem Finding.all_at {α : Type} (f : Finding α) (fs : List (Finding α)) (r : Env) :
    (all (f :: fs)).at r = (f.at r).bind fun v => ((all fs).at r).map fun vs => v :: vs := by
  rw [all.eq_def]
  dsimp only
  cases f <;> cases all fs <;> rfl

/-- Several domains with lists of values, side by side with these lists. -/
theorem Finding.all_right {r : Env} : (L : List (Finding (List Value) × (Env → Value → Prop))) →
    (∀ p ∈ L, ∀ r us, p.1.at r = some us → ∀ v, v ∈ us ↔ p.2 r v) → {vss : List (List Value)} →
    (Finding.all (L.map Prod.fst)).at r = some vss → vss.length = (L.map Prod.snd).length ∧
      ∀ p ∈ vss.zip (L.map Prod.snd), ∀ v, v ∈ p.1 ↔ p.2 r v
  | [], _, _, h => by cases h; exact ⟨rfl, nofun⟩
  | (f, D) :: L, hL, _, h => by
    rw [List.map_cons, all_at] at h
    obtain ⟨us, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vss, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    have ⟨len, mem⟩ := all_right L (fun p m => hL p (.tail _ m)) hv
    exact ⟨congrArg Nat.succ len, List.forall_mem_cons.mpr ⟨hL _ (.head _) r us hu, mem⟩⟩

theorem Estimate.atMost_holds {a b : Estimate} {v w : Option Value} {y : Env} (h : a.Sound v y)
    (k : b.Sound w y) {p q : Rat} (hv : v.bind Value.rational = some p)
    (hw : w.bind Value.rational = some q) (le : p ≤ q) : (a.atMost b).Holds y := by
  obtain ⟨v, rfl, hv'⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨w, rfl, hw'⟩ := Option.bind_eq_some_iff.mp hw
  refine Estimate.yes_holds (Estimate.withNumber_sound h nofun nofun fun A u p' e hA =>
    Estimate.withNumber_sound k nofun nofun fun B z q' e' hB =>
      ⟨fun _ => Guess.at_least hA hB ?_, nofun, fun h => absurd rfl (h true)⟩)
  cases e
  cases e'
  rw [rational_number] at hv' hw'
  cases hv'
  cases hw'
  exact le

/-- The two ends of a range are a condition that says the same as the range. -/
theorem within_right {ns : List Nat} {a b : Look} {f g : Fun} (ha : a.Right f) (hb : b.Right g)
    (depends : ∀ {r s}, Agree ns r s →
      (fun v => Between (f r) (g r) v) = fun v => Between (f s) (g s) v) (n : Nat) :
    (a.within b n ns).Right fun y => ∃ v, y.lookup n = some v ∧ Between (f y) (g y) v where
  depends r s k := by
    have e := depends fun m hm => k m (.tail _ hm)
    simp only [k n (.head _), congrFun e]
  holds r b e := by
    obtain ⟨v, hv, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp e
    rw [ha.value.at hv, hb.value.at hw]
    cases r.lookup n <;> simp [between_iff]
  claim := by
    rintro p r y c ⟨_, e, i, l, h, rfl, hl, hh, low, high⟩
    have hn : (Guess.name n p r).Sound (some (.int i)) y := e ▸ Guess.name_sound n p r y c
    exact .and (Estimate.atMost_holds (ha.guess p r y c) hn hl rfl low)
      (Estimate.atMost_holds hn (hb.guess p r y c) rfl hh high)

/-- The other way to search is about the same values. -/
theorem Pool.Right.other {p : Pool} {ns : List Nat} {D : Env → Value → Prop} (h : p.Right ns D) :
    p.other.Right ns D := by
  unfold Pool.other
  split
  · next e k =>
    refine fun n => ⟨?_, fun c hc => ?_⟩
    · exact {
        depends _ _ _ := rfl
        listed := nofun
        start := by
          rintro _ ⟨⟩ r _ ⟨i, rfl⟩
          exact ⟨i, (number_int i).symm, nofun, nofun, fun _ => ⟨i, rfl⟩⟩
        claim := nofun
        guess := nofun
        endless _ := ⟨_, rfl, fun _ _ => Iff.rfl⟩ }
    · cases hc
      exact (h n).within _ (by unfold Unknown.within; rw [k]; rfl)
  · exact fun n => ⟨{ (h n).item with guess := nofun }, (h n).within⟩

/-- The integers from one number up to another. -/
theorem range_right {ns : List Nat} {a b : Look} {f g : Fun} (ha : a.Right f) (hb : b.Right g)
    (depends : ∀ {r s}, Agree ns r s →
      (fun v => Between (f r) (g r) v) = fun v => Between (f s) (g s) v) :
    Pool.Right {
      values := some <| match a.value, b.value with
        | .sure a, .sure b => .sure fun r => span (a r) (b r)
        | a, b => .open fun r => (a.at r).bind fun a => (b.at r).map fun b => span a b
      start := some ⟨none, none, true⟩
      ends := some (a, b) } ns
      fun r v => Between (f r) (g r) v := fun n => ⟨{
  depends _ _ := depends
  listed := by
    rintro _ ⟨⟩ r vs h
    have : vs = span (f r) (g r) := by
      cases ea : a.value with
      | sure a' =>
        cases eb : b.value with
        | sure b' =>
          rw [ea, eb] at h
          cases h
          rw [ha.value.at (by rw [ea]; rfl), hb.value.at (by rw [eb]; rfl)]
        | «open» b' =>
          rw [ea, eb] at h
          change ((some (a' r)).bind fun a => (b' r).map fun b => span a b) = some vs at h
          obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
          rw [ha.value.at (by rw [ea]; exact hv), hb.value.at (by rw [eb]; exact hw)]
      | «open» a' =>
        rw [ea] at h
        obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [ha.value.at (by rw [ea]; exact hv), hb.value.at hw]
    subst this
    exact ⟨nodup_span _ _, fun v => mem_span⟩
  start := by
    rintro _ ⟨⟩ r _ ⟨i, l, h, rfl, -⟩
    exact ⟨i, (number_int i).symm, nofun, nofun, fun _ => ⟨i, rfl⟩⟩
  claim := by rintro _ ⟨⟩; exact (within_right ha hb depends n).claim
  guess := nofun
  endless := nofun },
  by rintro _ ⟨⟩; exact ⟨within_right ha hb depends n, fun _ _ ⟨i, _, _, e, _⟩ => ⟨i, e⟩⟩⟩

theorem results_numbers {read : Items → Option Reading.Values} {xs : Items} {g}
    (h : results read xs = some g) (r : Env) (us : List Value) (k : g r = some us) :
    ∀ v ∈ us, ∃ q, v = .number q := fun v m => by
  have defined {ws : Reading.Values} (m : v ∈ ws.filterMap fun q => q.map Value.number) :
      ∃ q, v = .number q := by
    obtain ⟨q, -, e⟩ := List.mem_filterMap.mp m
    obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨q, rfl⟩
  unfold results at h
  split at h
  · obtain ⟨ws, -, rfl⟩ := Option.map_eq_some_iff.mp h
    cases k
    exact defined m
  · cases h
    obtain ⟨ws, -, rfl⟩ := Option.map_eq_some_iff.mp k
    exact defined m

/-- The results of a family. -/
theorem from_right {ns : List Nat} {vs : Finding (List Value)} {g : Env → Option (List Value)}
    (h : ∀ r us, vs.at r = some us → (g r = some us ∨ g r = none ∧ us = []) ∧
      ∀ v ∈ us, ∃ q, v = .number q)
    (numbers : ∀ r us, g r = some us → ∀ v ∈ us, ∃ q, v = .number q)
    (depends : ∀ {r s}, Agree ns r s → g r = g s) :
    Pool.Right { values := some (vs.map Members.apart), start := some .everything } ns
      fun r v => ∃ us, g r = some us ∧ v ∈ us := Pool.right_of rfl fun _ => {
  depends a b k := by rw [depends k]
  listed := by
    rintro _ ⟨⟩ r us e
    rw [Finding.at_map] at e
    obtain ⟨us, hu, rfl⟩ := Option.map_eq_some_iff.mp e
    refine ⟨Members.apart_nodup _, fun v => Members.mem_apart.trans ?_⟩
    rcases (h r us hu).1 with k | ⟨k, rfl⟩ <;> simp [k]
  start := by
    rintro _ ⟨⟩ r v ⟨us, hu, m⟩
    obtain ⟨q, rfl⟩ := numbers r us hu v m
    exact ⟨q, rfl, .everything⟩
  claim := nofun
  guess := nofun
  endless := nofun }

/-! ### Rules in parts -/

theorem chain_both : (fs : List Fun) → {f : Fun} → chain both fs = some f → ∀ y,
    (f y = some (.bit true) ↔ ∀ g ∈ fs, g y = some (.bit true))
  | [], _, h, _ => nomatch h
  | [_], _, h, _ => nomatch h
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

/-- The parts of a rule: together they are true exactly if the rule is. -/
def Splits (ps : List Piece) (f : Fun) : Prop :=
  ∃ M : List (Piece × Fun), ps = M.map Prod.fst ∧ (∀ p ∈ M, p.1.Right p.2) ∧
    ∀ y, f y = some (.bit true) ↔ ∀ p ∈ M, p.2 y = some (.bit true)

/-- A rule as its only part. -/
theorem whole_right {d : Data} {l : Look} {f : Fun} (h : term (families library) d = some f)
    (k : l.Right f) : Splits [⟨mentions d, l⟩] f :=
  ⟨[(⟨mentions d, l⟩, f)], rfl, List.forall_mem_singleton.mpr ⟨k, fun _ _ => term_agree d h⟩,
    fun _ => by rw [List.forall_mem_singleton]⟩

theorem unknown_right : {xs : Items} → {l : Look} → Look.unknown xs = some l →
    ∃ f, unknown xs = some f ∧ l.Right f
  | .cons (.word n) .nil, _, h => by cases h; exact ⟨_, rfl, rfl, Guess.name_sound n⟩
  | .nil, _, h | .cons (.int _) _, _, h | .cons (.bool _) _, _, h | .cons (.list _) _, _, h
  | .cons (.object _) _, _, h | .cons (.word _) (.cons _ _), _, h => nomatch h

/-- The values of some expressions in a row, if all of them are settled. -/
theorem gather_right {L : List (Look × Fun)} (hL : ∀ p ∈ L, p.1.Right p.2) {r : Env}
    {vs : List Value} (h : gather ((L.map Prod.fst).map Look.value) r = some vs) :
    vs = Members.apart ((L.map Prod.snd).filterMap fun f => f r) := by
  unfold gather at h
  split at h
  · next settled =>
    cases h
    have : (L.map fun p => (p.1.value.at r).getD none) = L.map fun p => p.2 r :=
      List.map_congr_left fun p m => by
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp settled _
          (List.mem_map_of_mem (List.mem_map_of_mem m)))
        rw [hv, (hL p m).value.at hv]
        rfl
    refine congrArg Members.apart ?_
    simpa [List.filterMap_map, Function.comp_def] using congrArg (List.filterMap id) this
  · nomatch h

/-- A search answers questions about other unknowns, not questions of the dictionary. -/
theorem ask_word {w : Nat} {row : Env → Env → Prop} {fs : List Fun} {f : Fun}
    (h : ask w row fs = some f) : w ≠ w!"answer" := by
  rintro rfl
  unfold ask at h
  split at h
  · simp [counting, List.lookup] at h
  · simp [observing, List.lookup] at h
  · contradiction

mutual
/-- What `run` finds is the value that is meant. -/
theorem run_right : (d : Data) → {l : Look} → run library d = some l →
    ∃ f, term (families library) d = some f ∧ l.Right f
  | .int i, _, h => by rw [run] at h; cases h; exact ⟨_, by rw [term], Look.constant_right _⟩
  | .bool b, _, h => by rw [run] at h; cases h; exact ⟨_, by rw [term], Look.constant_right _⟩
  | .word w, _, h => by rw [run] at h; cases h; exact ⟨_, by rw [term], Look.constant_right _⟩
  | .object _, _, h => by rw [run] at h; contradiction
  | .list .nil, _, h => by rw [run] at h; contradiction
  | .list (.cons (.word w) xs), _, h => by
    rw [run] at h
    rw [term]
    split at h
    · next hw =>
      rw [ite_eq_left hw]
      exact unknown_right h
    · next hw => rw [ite_eq_right hw]; exact compute_right w xs h
  | .list (.cons (.int _) _), _, h => by simp [run] at h
  | .list (.cons (.bool _) _), _, h => by simp [run] at h
  | .list (.cons (.list _) _), _, h => by simp [run] at h
  | .list (.cons (.object _) _), _, h => by simp [run] at h

theorem compute_right (w : Nat) : (xs : Items) → {l : Look} → compute library w xs = some l →
    ∃ f, operation (families library) w xs = some f ∧ l.Right f
  | .nil, _, h => by
    rw [compute] at h
    split at h
    · next hw =>
      cases h
      exact ⟨_, by rw [operation.eq_def]; exact ite_eq_left hw, Look.constant_right _⟩
    · contradiction
  | .cons (.object fs) .nil, l, h => by
    rw [compute] at h
    split at h
    · next hw =>
      cases h
      have e : operation (families library) w (.cons (.object fs) .nil) = some (reply fs) := by
        rw [operation.eq_def]; exact ite_eq_left hw
      exact ⟨_, e, Look.about_right (fun _ _ => given_correct) (nothing_sound _)
        reply_agree⟩
    · contradiction
  | .cons (.object ds) (.cons d xs), l, h => by
    rw [compute] at h
    obtain ⟨us, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rule, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨es, he, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨L, rfl, hf, hL, -⟩ := unknowns_right ds hu
    obtain ⟨f, ht, right⟩ := run_right d hr
    obtain ⟨M, hm, hM, all⟩ := split_right d hr ht right
    obtain ⟨E, rfl, hs, hE⟩ := pieces_right xs he
    rw [hm] at hv
    obtain ⟨g, hg, right⟩ := reckon_right hL hM hE all hv
    have e : operation (families library) w (.cons (.object ds) (.cons d xs)) = some g := by
      rw [operation.eq_def]
      dsimp only
      rw [ite_eq_right (ask_word hg), hf, terms, ht, hs]
      exact hg
    exact ⟨g, e, Look.about_right right (nothing_sound g)
      (mentionedBy_inner (ask_word hg) ▸ operation_agree w _ e)⟩
  | .cons (.word w) xs, _, h => simple_right (.word w) h nofun (fun h => run_right _ h)
    (fun h => runs_right xs h) nofun
  | .cons (.int w) xs, _, h => simple_right (.int w) h nofun (fun h => run_right _ h)
    (fun h => runs_right xs h) nofun
  | .cons (.bool w) xs, _, h => simple_right (.bool w) h nofun (fun h => run_right _ h)
    (fun h => runs_right xs h) nofun
  | .cons (.list es) xs, _, h => simple_right (.list es) h nofun (fun h => run_right _ h)
    (fun h => runs_right xs h) fun _ he _ hf => by cases he; exact runs_right es hf

theorem runs_right : (xs : Items) → {ls : List Look} → runs library xs = some ls →
    ∃ L : List (Look × Fun), ls = L.map Prod.fst ∧
      terms (families library) xs = some (L.map Prod.snd) ∧ ∀ p ∈ L, p.1.Right p.2
  | .nil, _, h => by
    rw [runs] at h; cases h; exact ⟨[], rfl, by rw [terms]; rfl, List.forall_mem_nil _⟩
  | .cons x xs, _, h => by
    rw [runs] at h
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨f, hf, right⟩ := run_right x hl
    obtain ⟨L, rfl, ht, hL⟩ := runs_right xs hls
    exact ⟨(l, f) :: L, rfl, by rw [terms, hf, ht]; rfl, List.forall_mem_cons.mpr ⟨right, hL⟩⟩

theorem pieces_right : (xs : Items) → {ps : List Piece} → pieces library xs = some ps →
    ∃ L : List (Piece × Fun), ps = L.map Prod.fst ∧
      terms (families library) xs = some (L.map Prod.snd) ∧ ∀ p ∈ L, p.1.Right p.2
  | .nil, _, h => by
    rw [pieces] at h; cases h; exact ⟨[], rfl, by rw [terms]; rfl, List.forall_mem_nil _⟩
  | .cons x xs, _, h => by
    rw [pieces] at h
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨f, hf, right⟩ := run_right x hl
    obtain ⟨L, rfl, ht, hL⟩ := pieces_right xs hls
    exact ⟨(⟨mentions x, l⟩, f) :: L, rfl, by rw [terms, hf, ht]; rfl,
      List.forall_mem_cons.mpr ⟨⟨right, fun _ _ => term_agree x hf⟩, hL⟩⟩

/-- The parts of a rule are true together exactly if the rule is true. -/
theorem split_right : (d : Data) → {l : Look} → run library d = some l → {f : Fun} →
    term (families library) d = some f → l.Right f →
      Splits ((split library d).getD [⟨mentions d, l⟩]) f
  | .list (.cons (.word w) xs), l, h, f, ht, right => by
    cases hs : split library (.list (.cons (.word w) xs)) with
    | none => exact whole_right ht right
    | some ps =>
      rw [split] at hs
      split at hs
      · next hw =>
        subst hw
        obtain ⟨fs, M, e, rfl, hM, all⟩ := splits_right xs hs
        refine ⟨M, rfl, hM, fun y => ?_⟩
        rw [← all y]
        rw [term, ite_eq_right (by decide)] at ht
        cases xs with
        | nil => simp [operation] at ht
        | cons x xs =>
          rw [terms] at e
          obtain ⟨g, hg, e⟩ := Option.bind_eq_some_iff.mp e
          obtain ⟨gs, hgs, rfl⟩ := Option.map_eq_some_iff.mp e
          rw [operation_simple (fun ds k => by rw [k, term] at hg; nomatch hg),
            ite_eq_right (by decide),
            show operators.lookup w!"and" = some (chain both) from rfl] at ht
          simp only [hg, hgs, Option.bind_some] at ht
          exact chain_both _ ht y
      · contradiction
  | .word w, l, _, f, ht, right => by rw [split]; exact whole_right ht right; nofun
  | .int i, l, _, f, ht, right => by rw [split]; exact whole_right ht right; nofun
  | .bool b, l, _, f, ht, right => by rw [split]; exact whole_right ht right; nofun
  | .object _, _, h, _, _, _ => by rw [run] at h; contradiction
  | .list .nil, _, h, _, _, _ => by rw [run] at h; contradiction
  | .list (.cons (.int _) _), _, h, _, _, _ => by simp [run] at h
  | .list (.cons (.bool _) _), _, h, _, _, _ => by simp [run] at h
  | .list (.cons (.list _) _), _, h, _, _, _ => by simp [run] at h
  | .list (.cons (.object _) _), _, h, _, _, _ => by simp [run] at h

theorem splits_right : (xs : Items) → {ps : List Piece} → splits library xs = some ps →
    ∃ fs, ∃ M : List (Piece × Fun), terms (families library) xs = some fs ∧ ps = M.map Prod.fst ∧
      (∀ p ∈ M, p.1.Right p.2) ∧
      ∀ y, (∀ f ∈ fs, f y = some (.bit true)) ↔ ∀ p ∈ M, p.2 y = some (.bit true)
  | .nil, _, h => by
    rw [splits] at h; cases h
    exact ⟨[], [], by rw [terms], rfl, List.forall_mem_nil _, fun _ =>
      iff_of_true (List.forall_mem_nil _) (List.forall_mem_nil _)⟩
  | .cons x xs, _, h => by
    rw [splits] at h
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨f, hf, right⟩ := run_right x hl
    obtain ⟨M, hm, hM, one⟩ := split_right x hl hf right
    obtain ⟨fs, N, ht, rfl, hN, all⟩ := splits_right xs hp
    refine ⟨f :: fs, M ++ N, by rw [terms, hf, ht]; rfl, by rw [hm, List.map_append],
      List.forall_mem_append.mpr ⟨hM, hN⟩, fun y => ?_⟩
    rw [List.forall_mem_cons, List.forall_mem_append, one y, all y]

theorem pool_right : (d : Data) → {p : Pool} → pool library d = some p →
    ∃ D, domain (families library) d = some D ∧ p.Right (mentions d) D
  | .word w, _, h => by
    rw [pool] at h
    rw [domain]
    split at h
    · next hw => rw [ite_eq_left hw]; cases h; exact ⟨_, rfl, integers_right _⟩
    · next hw =>
      rw [ite_eq_right hw]
      split at h
      · next hw => rw [ite_eq_left hw]; cases h; exact ⟨_, rfl, rationals_right _⟩
      · contradiction
  | .list xs, _, h => by
    rw [pool] at h
    obtain ⟨ls, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨L, rfl, ht, hL⟩ := runs_right xs hl
    have e : domain (families library) (.list xs) =
        some fun r v => ∃ f ∈ L.map Prod.snd, f r = some v := by rw [domain, ht]; rfl
    refine ⟨_, e, listed_right (domain_agree _ e) (fun r vs h => ?_) fun F hF g r y c v hv => ?_⟩
    rotate_left
    · match L, hL, hF, hv with
      | [(l, f)], hL, rfl, ⟨_, .head _, e⟩ => exact e ▸ (hL _ (.head _)).guess g r y c
    have : vs = Members.apart ((L.map Prod.snd).filterMap fun f => f r) := by
      split at h
      · next fs hs =>
        cases h
        have := Finding.sures_right (L.map fun p => (p.1.value, p.2))
          (List.forall_mem_map.mpr fun p m => (hL p m).value) (fs := fs)
          (by rw [List.map_map] at hs ⊢; exact hs)
        rw [this, List.map_map]
        rfl
      · exact gather_right hL h
    subst this
    exact ⟨Members.apart_nodup _, fun v => Members.mem_apart.trans List.mem_filterMap⟩
  | .object (.cons n (.list xs) .nil), _, h => by
    rw [pool] at h
    split at h
    · next hn =>
      obtain ⟨ls, hl, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨L, rfl, ht, hL⟩ := runs_right xs hl
      match L, h with
      | [(a, f), (b, g)], h =>
        cases h
        have e : domain (families library) (.object (.cons n (.list xs) .nil)) =
            some fun r v => Between (f r) (g r) v := by rw [domain, ite_eq_left hn, ht]; rfl
        exact ⟨_, e, range_right (hL _ (.head _)) (hL _ (.tail _ (.head _))) (domain_agree _ e)⟩
    · next hn =>
      split at h
      · next hm =>
        obtain ⟨⟨F, ys⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨vs, hv, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨g, hg, all⟩ := supplied_right hv
        have hs := source_supply hs
        have e : domain (families library) (.object (.cons n (.list xs) .nil)) =
            some fun r v => ∃ us, g r = some us ∧ v ∈ us := by
          rw [domain, ite_eq_right hn, ite_eq_left hm, hs]
          show Option.map _ (results F.read ys) = _
          rw [F.exact, hg]
          rfl
        refine ⟨_, e, from_right all (results_numbers hg) fun k => ?_⟩
        rw [mentions, mentionedIn, mentionedIn] at k
        cases plain : asked xs with
        | none => exact results_agree hg (source_mentions hs ▸ k.left.entries plain)
        | some fs => exact results_asked hg hs plain _ _
      · next hm =>
        split at h
        · next hs =>
          obtain ⟨vs, hv, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨L, rfl, ha, hL⟩ := pools_right xs hv
          have e : domain (families library) (.object (.cons n (.list xs) .nil)) = some fun r v =>
              ∃ ms, v = .set ms ∧ Ordered ms ∧ ∀ m ∈ ms, Across (L.map Prod.snd) r m := by
            rw [domain, ite_eq_right hn, ite_eq_right hm, ite_eq_left hs, ha]; rfl
          refine ⟨_, e, listed_right (domain_agree _ e) (fun r us k => ?_) nofun⟩
          rw [Finding.at_map] at k
          obtain ⟨vss, hk, rfl⟩ := Option.map_eq_some_iff.mp k
          have ⟨len, mem⟩ := Finding.all_right L hL hk
          exact Members.subsets_right len mem
        · next hs =>
          split at h
          · next hi =>
            obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨f, hf, right⟩ := run_right (.list xs) hl
            have e : domain (families library) (.object (.cons n (.list xs) .nil)) = some fun r v =>
                ∃ ms a, f r = some (.set ms) ∧ [a] ∈ ms ∧ v = a.value := by
              rw [domain, ite_eq_right hn, ite_eq_right hm, ite_eq_right hs, ite_eq_left hi, hf]
              rfl
            refine ⟨_, e, listed_right (domain_agree _ e) (fun r us k => ?_) nofun⟩
            rw [Finding.at_map] at k
            obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp k
            rw [right.value.at hu]
            exact Members.singles_right u
          · contradiction
  | .int _, _, h => by simp [pool] at h
  | .bool _, _, h => by simp [pool] at h
  | .object .nil, _, h => by simp [pool] at h
  | .object (.cons _ (.word _) _), _, h => by simp [pool] at h
  | .object (.cons _ (.int _) _), _, h => by simp [pool] at h
  | .object (.cons _ (.bool _) _), _, h => by simp [pool] at h
  | .object (.cons _ (.object _) _), _, h => by simp [pool] at h
  | .object (.cons _ (.list _) (.cons _ _ _)), _, h => by simp [pool] at h

theorem pools_right : (ds : Items) → {vs : List (Finding (List Value))} →
    pools library ds = some vs →
    ∃ L : List (Finding (List Value) × (Env → Value → Prop)), vs = L.map Prod.fst ∧
      axes (families library) ds = some (L.map Prod.snd) ∧
        ∀ p ∈ L, ∀ r us, p.1.at r = some us → ∀ v, v ∈ us ↔ p.2 r v
  | .nil, _, h => by
    rw [pools] at h; cases h; exact ⟨[], rfl, by rw [axes]; rfl, List.forall_mem_nil _⟩
  | .cons d ds, _, h => by
    rw [pools] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨D, hD, right⟩ := pool_right d hp
    obtain ⟨L, rfl, ha, hL⟩ := pools_right ds hls
    exact ⟨(vs, D) :: L, rfl, by rw [axes, hD, ha]; rfl, List.forall_mem_cons.mpr
      ⟨fun r us k => (((right 0).plain (congrArg Option.isSome hv)).listed vs.at
        (congrArg (Option.map _) hv) r us k).2, hL⟩⟩

theorem unknowns_right : (ds : Fields) → {us : List Unknown} → unknowns library ds = some us →
    ∃ L : List (Unknown × (Env → Value → Prop)), us = L.map Prod.fst ∧
      frame (families library) ds = some (Row (ranges L)) ∧ (∀ p ∈ L, p.1.Right p.2) ∧
        us.map Unknown.name = Fields.names ds
  | .nil, _, h => by
    rw [unknowns] at h; cases h; exact ⟨[], rfl, by rw [frame]; rfl, List.forall_mem_nil _, rfl⟩
  | .cons n d ds, _, h => by
    rw [unknowns] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨us, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨D, hD, right⟩ := pool_right d hp
    obtain ⟨L, rfl, hf, hL, names⟩ := unknowns_right ds hu
    refine ⟨(⟨n, mentions d, if library.turns n d then p.other else p⟩, D) :: L, rfl,
      by rw [frame, hD, hf]; rfl, List.forall_mem_cons.mpr ⟨?_, hL⟩,
      by rw [List.map_cons, names]; rfl⟩
    split
    · exact right.other n
    · exact right n
end

/-- Whatever `run` settles is the value that is meant. -/
theorem run_correct (d : Data) {l : Look} (h : run library d = some l) :
    ∃ f, term (families library) d = some f ∧ l.value.Right f := by
  obtain ⟨f, hf, right⟩ := run_right d h
  exact ⟨f, hf, right.value⟩

end Problema.General
