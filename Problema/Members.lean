import Problema.Observe
/-!
Sets as lists. A set is the list of its members in increasing order. `ordered_unique` says that no
other list in this order has the same members. So two sets are the same value if and only if they
have the same members. The rest of the file calculates such lists.
-/

namespace Problema.General

open Bounds (natural integer natural_eq integer_eq)
open scoped Bounds

/-! ### Each set is one list -/

/-- The tuple `a` stands before the tuple `b`. -/
def Before (a b : Tuple) : Prop := a.map Atom.place < b.map Atom.place

theorem before_irrefl (a : Tuple) : ¬ Before a a :=
  List.lex_irrefl (List.lex_irrefl fun _ => Rat.lt_irrefl) _

theorem less_trans {x y z : Rat} (h : x < y) (k : y < z) : x < z :=
  Rat.not_le.mp fun l => Rat.not_le.mpr k (Rat.le_trans l (Rat.le_of_lt h))

theorem before_trans {a b c : Tuple} (h : Before a b) (k : Before b c) : Before a c :=
  List.lex_trans (List.lex_trans less_trans) h k

theorem Ordered.nodup {ms : List Tuple} (h : Ordered ms) : ms.Nodup :=
  h.imp fun h e => before_irrefl _ (Eq.mp (congrArg (Before · _) e) h)

/-- Two lists in increasing order with the same members are the same list. -/
theorem ordered_unique : {a b : List Tuple} → Ordered a → Ordered b →
    (∀ m, m ∈ a ↔ m ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], m :: _, _, _, h => nomatch (h m).mpr (.head _)
  | m :: _, [], _, _, h => nomatch (h m).mp (.head _)
  | m :: a, n :: b, ha, hb, h => by
    have ⟨before, ha⟩ := List.pairwise_cons.mp ha
    have ⟨before', hb⟩ := List.pairwise_cons.mp hb
    have first : m = n :=
      (List.mem_cons.mp ((h m).mp (.head _))).elim id fun hm =>
        (List.mem_cons.mp ((h n).mpr (.head _))).elim Eq.symm fun hn =>
          absurd (before_trans (before' m hm) (before n hn)) (before_irrefl _)
    -- The first tuple is not among the others, because it stands before them.
    have rest {c d : List Tuple} (hc : ∀ k ∈ c, Before n k) {k} (hk : k ∈ c) (hd : k ∈ n :: d) :
        k ∈ d :=
      (List.mem_cons.mp hd).resolve_left fun e => before_irrefl _ (e ▸ hc k hk)
    rw [first] at before h ⊢
    exact congrArg _ (ordered_unique ha hb fun k =>
      ⟨fun hk => rest before hk ((h k).mp (.tail _ hk)),
        fun hk => rest before' hk ((h k).mpr (.tail _ hk))⟩)

theorem Collects.unique {p : Tuple → Prop} {v w : Value} (h : Collects p v)
    (k : Collects p w) : v = w := by
  obtain ⟨a, rfl, ha, hp⟩ := h
  obtain ⟨b, rfl, hb, hq⟩ := k
  exact congrArg Value.set (ordered_unique ha hb fun m => (hp m).trans (hq m).symm)

namespace Members

/-! ### How two members compare -/

/-- How two integers compare. -/
noncomputable def compareInts (i j : Int) : Ordering :=
  if% Int.blt' i j then .lt else if% Int.beq' i j then .eq else .gt

/-- How two words compare, letter by letter. `n` bounds the number of letters. -/
noncomputable def compareWords (n : Nat) : Nat → Nat → Ordering :=
  n.rec (fun _ w => if% Nat.beq w 0 then .eq else .lt) fun _ go v w =>
    if% Nat.beq v w then .eq
    else if% Nat.beq v 0 then .lt
    else if% Nat.beq w 0 then .gt
    else if% Nat.beq (Nat.mod v 256) (Nat.mod w 256) then go (Nat.div v 256) (Nat.div w 256)
    else if% Nat.blt (Nat.mod v 256) (Nat.mod w 256) then .lt else .gt

/-- How the places of two values compare. -/
noncomputable def compareParts (a b : Atom) : Ordering :=
  a.rec
    (fun i => b.rec (fun j => compareInts i j)
      (fun q => if% Int.blt' q.num (Int.mul_k i (.ofNat q.den)) then .gt else .lt)
      (fun _ => .lt) fun _ => .lt)
    (fun p => b.rec (fun j => if% Int.blt' p.num (Int.mul_k j (.ofNat p.den)) then .lt else .gt)
      (fun q => compareInts (Int.mul_k p.num (.ofNat q.den)) (Int.mul_k q.num (.ofNat p.den)))
      (fun _ => .lt) fun _ => .lt)
    (fun x => b.rec (fun _ => .gt) (fun _ => .gt)
      (fun y => if% x then if% y then .eq else .gt else if% y then .lt else .eq) fun _ => .lt)
    fun v => b.rec (fun _ => .gt) (fun _ => .gt) (fun _ => .gt) fun w =>
      compareWords (Nat.add (Nat.div (Nat.log2 v) 8) 1) v w

/-- How two tuples compare. -/
noncomputable def order (a : Tuple) : Tuple → Ordering :=
  a.rec (fun b => b.rec .eq fun _ _ _ => .lt) fun x _ go b =>
    b.rec .gt fun y b _ => (compareParts x y).rec .lt (go b) .gt

/-- What the outcome of a comparison means. -/
def Tells {α : Type} (before : α → α → Prop) (a b : α) : Ordering → Prop
  | .lt => before a b
  | .eq => a = b
  | .gt => before b a

theorem compareInts_tells (i j : Int) : Tells (· < ·) i j (compareInts i j) := by
  unfold compareInts
  cases h : Int.blt' i j with
  | true => exact (Int.blt'_eq_true i j).mp h
  | false =>
    cases k : Int.beq' i j with
    | true => exact (Int.beq'_eq i j).mp k
    | false =>
      have h := (Int.blt'_eq_false i j).mp h
      have k := (Int.beq'_ne i j).mp k
      show j < i
      omega

theorem Tells.of_iff {α β : Type} {r : α → α → Prop} {s : β → β → Prop} {a b : α} {c d : β}
    (less : r a b → s c d) (same : a = b → c = d) (more : r b a → s d c) :
    {o : Ordering} → Tells r a b o → Tells s c d o
  | .lt, h => less h
  | .eq, h => same h
  | .gt, h => more h

/-- The letters of a word as numbers that are compared. -/
abbrev letters (w : Nat) : List Rat := (Word.bytes w).map Nat.cast

theorem letters_cons {w : Nat} (h : w ≠ 0) :
    letters w = (Nat.cast (w % 256) : Rat) :: letters (w / 256) := by
  rw [letters, Word.bytes_eq, ite_eq_right h, List.map_cons]

theorem compareWords_tells : (n : Nat) → (v w : Nat) → v < 256 ^ n →
    Tells (fun v w => letters v < letters w) v w (compareWords n v w)
  | 0, v, w, h => by
    have hv : v = 0 := by simp only [Nat.pow_zero] at h; omega
    subst hv
    show Tells _ _ _ (Bool.rec _ _ (Nat.beq w 0))
    cases e : Nat.beq w 0 with
    | true => exact (Nat.eq_of_beq_eq_true e).symm
    | false =>
      show letters 0 < letters w
      rw [letters_cons (Nat.ne_of_beq_eq_false e)]
      exact List.nil_lt_cons _ _
  | n + 1, v, w, h => by
    show Tells _ _ _ (Bool.rec _ _ (Nat.beq v w))
    cases e : Nat.beq v w with
    | true => exact Nat.eq_of_beq_eq_true e
    | false =>
    have ne := Nat.ne_of_beq_eq_false e
    show Tells _ _ _ (Bool.rec _ _ (Nat.beq v 0))
    cases e : Nat.beq v 0 with
    | true =>
      cases Nat.eq_of_beq_eq_true e
      show letters 0 < letters w
      rw [letters_cons fun h => ne h.symm]
      exact List.nil_lt_cons _ _
    | false =>
    have hv := Nat.ne_of_beq_eq_false e
    show Tells _ _ _ (Bool.rec _ _ (Nat.beq w 0))
    cases e : Nat.beq w 0 with
    | true =>
      cases Nat.eq_of_beq_eq_true e
      show letters 0 < letters v
      rw [letters_cons hv]
      exact List.nil_lt_cons _ _
    | false =>
    have hw := Nat.ne_of_beq_eq_false e
    show Tells _ _ _ (Bool.rec _ _ (Nat.beq (v % 256) (w % 256)))
    cases e : Nat.beq (v % 256) (w % 256) with
    | true =>
      have e := Nat.eq_of_beq_eq_true e
      have less : v / 256 < 256 ^ n := by
        rw [Nat.pow_succ, Nat.mul_comm] at h
        exact Nat.div_lt_of_lt_mul h
      refine (compareWords_tells n (v / 256) (w / 256) less).of_iff (fun h => ?_)
        (fun h => by rw [← Nat.div_add_mod v 256, h, e, Nat.div_add_mod]) fun h => ?_
      · rw [letters_cons hv, letters_cons hw, e]
        exact List.Lex.cons h
      · rw [letters_cons hv, letters_cons hw, e]
        exact List.Lex.cons h
    | false =>
    have ne := Nat.ne_of_beq_eq_false e
    show Tells _ _ _ (Bool.rec _ _ (Nat.blt (v % 256) (w % 256)))
    cases e : Nat.blt (v % 256) (w % 256) with
    | true =>
      show letters v < letters w
      rw [letters_cons hv, letters_cons hw]
      exact List.Lex.rel (Rat.natCast_lt_natCast.mpr (Nat.blt_eq.mp e))
    | false =>
      show letters w < letters v
      rw [letters_cons hv, letters_cons hw]
      refine List.Lex.rel (Rat.natCast_lt_natCast.mpr (Nat.lt_of_le_of_ne ?_ (Ne.symm ne)))
      exact Nat.le_of_not_lt fun h => by rw [Nat.blt_eq.mpr h] at e; contradiction

theorem below_int (q : Rat) (i : Int) :
    Int.blt' q.num (Int.mul_k i (.ofNat q.den)) = true ↔ q < i := by
  rw [Int.blt'_eq_true, Int.mul_k_eq, Rat.lt_iff]
  simp

theorem part_tells (a b : Atom) :
    Tells (fun a b : Atom => a.place < b.place) a b (compareParts a b) := by
  have size {x p q : Rat} {l m : List Rat} (h : p < q) : x :: p :: l < x :: q :: m :=
    List.Lex.cons (List.Lex.rel h)
  have mark {x p q : Rat} (h : ¬ q < p) : [x, p, 0] < [x, q, 1] := by
    by_cases k : p < q
    · exact size k
    · cases Rat.le_antisymm (Rat.not_lt.mp h) (Rat.not_lt.mp k)
      exact List.Lex.cons (List.Lex.cons (List.Lex.rel (by decide)))
  have mixed (i : Int) (q : Rat) : Tells (fun a b : Atom => a.place < b.place) (.int i) (.ratio q)
      (if% Int.blt' q.num (Int.mul_k i (.ofNat q.den)) then .gt else .lt) := by
    cases e : Int.blt' q.num (Int.mul_k i (.ofNat q.den)) with
    | true => exact size ((below_int q i).mp e)
    | false =>
      exact mark fun h => by rw [(below_int q i).mpr h] at e; contradiction
  cases a with
  | int i =>
    cases b with
    | int j =>
      refine (compareInts_tells i j).of_iff (fun h => ?_) (congrArg _) fun h => ?_ <;>
        exact size (Rat.intCast_lt_intCast.mpr h)
    | ratio q => exact mixed i q
    | bit _ | word _ => exact List.Lex.rel (by decide)
  | ratio p =>
    cases b with
    | int j =>
      have := mixed j p
      show Tells _ _ _ (if% Int.blt' p.num (Int.mul_k j (.ofNat p.den)) then .lt else .gt)
      cases e : Int.blt' p.num (Int.mul_k j (.ofNat p.den)) <;> rw [e] at this <;> exact this
    | ratio q =>
      refine (compareInts_tells _ _).of_iff (fun h => ?_) (fun h => ?_) fun h => ?_ <;>
        rw [Int.mul_k_eq, Int.mul_k_eq] at h
      · exact size ((Rat.lt_iff p q).mpr h)
      · exact congrArg _ (Rat.eq_iff_mul_eq_mul.mpr h)
      · exact size ((Rat.lt_iff q p).mpr h)
    | bit _ | word _ => exact List.Lex.rel (by decide)
  | bit x =>
    cases b with
    | int _ | ratio _ => exact List.Lex.rel (by decide)
    | bit y =>
      cases x <;> cases y
      · rfl
      · exact List.Lex.cons (List.Lex.rel (by decide))
      · exact List.Lex.cons (List.Lex.rel (by decide))
      · rfl
    | word _ => exact List.Lex.rel (by decide)
  | word v =>
    cases b with
    | int _ | ratio _ | bit _ => exact List.Lex.rel (by decide)
    | word w =>
      have bound : v < 256 ^ (v.log2 / 8 + 1) := by
        have h1 : v < 2 ^ (v.log2 + 1) := Nat.lt_log2_self
        have h2 : 2 ^ (v.log2 + 1) ≤ 2 ^ (8 * (v.log2 / 8 + 1)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : 2 ^ (8 * (v.log2 / 8 + 1)) = 256 ^ (v.log2 / 8 + 1) := by
          rw [Nat.pow_mul]
        omega
      have tells := compareWords_tells (Nat.add (Nat.div (Nat.log2 v) 8) 1) v w bound
      refine tells.of_iff (fun h => ?_) (congrArg _) fun h => ?_ <;> exact List.Lex.cons h

/-- The comparison of two tuples is right. So one of two different tuples stands before the
other. -/
theorem order_tells : (a b : Tuple) → Tells Before a b (order a b)
  | [], [] => rfl
  | [], _ :: _ => List.nil_lt_cons _ _
  | _ :: _, [] => List.nil_lt_cons _ _
  | x :: a, y :: b => by
    have head := part_tells x y
    show Tells _ _ _ (Ordering.rec _ _ _ (compareParts x y))
    cases e : compareParts x y with
    | lt => rw [e] at head; exact List.Lex.rel head
    | gt => rw [e] at head; exact List.Lex.rel head
    | eq =>
      rw [e] at head
      cases (head : x = y)
      refine (order_tells a b).of_iff (fun h => ?_) (congrArg _) fun h => ?_ <;>
        exact List.Lex.cons h

/-! ### Lists in increasing order -/

/-- Whether the tuples stand in increasing order, each of them once. -/
noncomputable def sorted (l : List Tuple) : Bool :=
  l.rec true fun a l rest => l.rec true fun b _ _ => (order a b).rec rest false false

theorem sorted_iff : (l : List Tuple) → (sorted l = true ↔ Ordered l)
  | [] => iff_of_true rfl .nil
  | [a] => iff_of_true rfl (List.pairwise_singleton _ _)
  | a :: b :: l => by
    have ih := sorted_iff (b :: l)
    have tells := order_tells a b
    show Ordering.rec (sorted (b :: l)) false false (order a b) = true ↔ _
    rw [Ordered, List.pairwise_cons]
    cases e : order a b <;> rw [e] at tells
    · refine ih.trans ⟨fun h => ⟨List.forall_mem_cons.mpr ⟨tells, fun m hm => ?_⟩, h⟩, And.right⟩
      exact before_trans tells ((List.pairwise_cons.mp h).1 m hm)
    · exact iff_of_false nofun fun h => before_irrefl b ((tells : a = b) ▸ h.1 b (.head _))
    · exact iff_of_false nofun fun h => before_irrefl a (before_trans (h.1 b (.head _)) tells)

/-- Put two lists in increasing order together. A tuple that stands in both is taken once. -/
noncomputable def merge (a : List Tuple) : List Tuple → List Tuple :=
  a.rec (fun b => b) fun x a go b =>
    b.rec (x :: a) fun y b rest => (order x y).rec (x :: go (y :: b)) (x :: go b) (y :: rest)

theorem merge_cons (x y : Tuple) (a b : List Tuple) : merge (x :: a) (y :: b) =
    (order x y).rec (x :: merge a (y :: b)) (x :: merge a b) (y :: merge (x :: a) b) := rfl

theorem mem_merge {m : Tuple} : (a b : List Tuple) → (m ∈ merge a b ↔ m ∈ a ∨ m ∈ b)
  | [], b => by simp [merge]
  | x :: a, [] => by simp [merge]
  | x :: a, y :: b => by
    have tells := order_tells x y
    rw [merge_cons]
    cases e : order x y with
    | lt => simp only [List.mem_cons, mem_merge a (y :: b), or_assoc]
    | eq =>
      rw [e] at tells
      cases (tells : x = y)
      simp only [List.mem_cons, mem_merge a b]
      exact or_or_distrib_left
    | gt =>
      simp only [List.mem_cons, mem_merge (x :: a) b]
      exact or_left_comm

theorem merge_ordered : {a b : List Tuple} → Ordered a → Ordered b → Ordered (merge a b)
  | [], b, _, h => h
  | x :: a, [], h, _ => h
  | x :: a, y :: b, ha, hb => by
    have tells := order_tells x y
    have ⟨hx, ha'⟩ := List.pairwise_cons.mp ha
    have ⟨hy, hb'⟩ := List.pairwise_cons.mp hb
    rw [merge_cons]
    cases e : order x y with
    | lt =>
      rw [e] at tells
      refine List.pairwise_cons.mpr ⟨fun m hm => ?_, merge_ordered ha' hb⟩
      rcases (mem_merge _ _).mp hm with hm | hm
      · exact hx m hm
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact tells
        · exact before_trans tells (hy m hm)
    | eq =>
      rw [e] at tells
      cases (tells : x = y)
      refine List.pairwise_cons.mpr ⟨fun m hm => ?_, merge_ordered ha' hb'⟩
      exact ((mem_merge _ _).mp hm).elim (hx m) (hy m)
    | gt =>
      rw [e] at tells
      refine List.pairwise_cons.mpr ⟨fun m hm => ?_, merge_ordered ha hb'⟩
      rcases (mem_merge _ _).mp hm with hm | hm
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact tells
        · exact before_trans tells (hx m hm)
      · exact hy m hm

theorem exists_cons {m : Tuple} {a : List Tuple} {ps : List (List Tuple)} :
    (∃ p ∈ a :: ps, m ∈ p) ↔ m ∈ a ∨ ∃ p ∈ ps, m ∈ p :=
  ⟨fun ⟨p, hp, hm⟩ => (List.mem_cons.mp hp).elim (fun e => .inl (e ▸ hm)) fun hp =>
      .inr ⟨p, hp, hm⟩,
    fun h => h.elim (fun hm => ⟨a, .head _, hm⟩) fun ⟨p, hp, hm⟩ => ⟨p, .tail _ hp, hm⟩⟩

/-- Cut a list into parts that are in increasing order. -/
noncomputable def strands (l : List Tuple) : List (List Tuple) :=
  l.rec [] fun x _ ps => ps.rec [[x]] fun p ps _ => p.rec ([x] :: ps) fun y _ _ =>
    (order x y).rec ((x :: p) :: ps) (p :: ps) ([x] :: p :: ps)

theorem strands_right : (l : List Tuple) →
    (∀ p ∈ strands l, Ordered p) ∧ ∀ m, (∃ p ∈ strands l, m ∈ p) ↔ m ∈ l
  | [] => ⟨nofun, fun m => ⟨nofun, nofun⟩⟩
  | x :: l => by
    have ⟨ordered, mem⟩ := strands_right l
    have one : Ordered [x] := List.pairwise_singleton _ _
    have step : strands (x :: l) = (strands l).rec [[x]] fun p ps _ =>
      p.rec ([x] :: ps) fun y _ _ =>
        (order x y).rec ((x :: p) :: ps) (p :: ps) ([x] :: p :: ps) := rfl
    simp only [List.mem_cons, ← mem]
    match e : strands l with
    | [] =>
      rw [step, e]
      refine ⟨List.forall_mem_cons.mpr ⟨one, nofun⟩, fun m => ?_⟩
      rw [exists_cons, List.mem_singleton]
    | [] :: ps =>
      rw [step, e]
      have rest := (List.forall_mem_cons.mp (e ▸ ordered)).2
      refine ⟨List.forall_mem_cons.mpr ⟨one, rest⟩, fun m => ?_⟩
      rw [exists_cons, exists_cons, List.mem_singleton]
      exact or_congr_right (or_iff_right nofun).symm
    | (y :: p) :: ps =>
      rw [e] at ordered
      have ⟨hp, hps⟩ := List.forall_mem_cons.mp ordered
      have tells := order_tells x y
      rw [step, e]
      dsimp only
      cases o : order x y with
      | lt =>
        rw [o] at tells
        refine ⟨List.forall_mem_cons.mpr ⟨List.pairwise_cons.mpr ⟨fun m hm => ?_, hp⟩, hps⟩,
          fun m => by rw [exists_cons, exists_cons, List.mem_cons, or_assoc]⟩
        rcases List.mem_cons.mp hm with rfl | hm
        · exact tells
        · exact before_trans tells ((List.pairwise_cons.mp hp).1 m hm)
      | eq =>
        rw [o] at tells
        cases (tells : x = y)
        exact ⟨ordered, fun m => ⟨.inr, fun h => h.elim
          (fun h => exists_cons.mpr (.inl (h ▸ .head _))) id⟩⟩
      | gt => exact ⟨List.forall_mem_cons.mpr ⟨one, ordered⟩,
          fun m => by rw [exists_cons (a := [x]), List.mem_singleton]⟩

/-- Put neighbours together. -/
noncomputable def round : List (List Tuple) → List (List Tuple)
  | a :: b :: ps => merge a b :: round ps
  | ps => ps

theorem round_right : (ps : List (List Tuple)) → (∀ p ∈ ps, Ordered p) →
    (∀ p ∈ round ps, Ordered p) ∧ ∀ m, (∃ p ∈ round ps, m ∈ p) ↔ ∃ p ∈ ps, m ∈ p
  | [], h | [_], h => ⟨h, fun _ => Iff.rfl⟩
  | a :: b :: ps, h => by
    have ⟨ha, h⟩ := List.forall_mem_cons.mp h
    have ⟨hb, h⟩ := List.forall_mem_cons.mp h
    have ⟨ordered, mem⟩ := round_right ps h
    rw [round]
    exact ⟨List.forall_mem_cons.mpr ⟨merge_ordered ha hb, ordered⟩,
      fun m => by rw [exists_cons, exists_cons, exists_cons, mem_merge, mem, or_assoc]⟩

/-- Put lists in increasing order together: `n` times neighbours, then all that are left. -/
noncomputable def joined : Nat → List (List Tuple) → List Tuple
  | _, [] => []
  | _, [p] => p
  | 0, ps => ps.foldr merge []
  | n + 1, ps => joined n (round ps)

theorem foldr_right : (ps : List (List Tuple)) → (∀ p ∈ ps, Ordered p) →
    Ordered (ps.foldr merge []) ∧ ∀ m, m ∈ ps.foldr merge [] ↔ ∃ p ∈ ps, m ∈ p
  | [], _ => ⟨.nil, by simp⟩
  | p :: ps, h => by
    have ⟨hp, h⟩ := List.forall_mem_cons.mp h
    have ⟨ordered, mem⟩ := foldr_right ps h
    exact ⟨merge_ordered hp ordered,
      fun m => by rw [List.foldr_cons, mem_merge, mem, exists_cons]⟩

theorem joined_right : (n : Nat) → (ps : List (List Tuple)) → (∀ p ∈ ps, Ordered p) →
    Ordered (joined n ps) ∧ ∀ m, m ∈ joined n ps ↔ ∃ p ∈ ps, m ∈ p
  | 0, [], _ | _ + 1, [], _ => ⟨.nil, by simp [joined]⟩
  | 0, [p], h | _ + 1, [p], h => ⟨h p (.head _), by simp [joined]⟩
  | 0, a :: b :: ps, h => foldr_right (a :: b :: ps) h
  | n + 1, a :: b :: ps, h =>
    have ⟨ordered, mem⟩ := round_right (a :: b :: ps) h
    have ⟨h, k⟩ := joined_right n (round (a :: b :: ps)) ordered
    ⟨h, fun m => (k m).trans (mem m)⟩

/-- The tuples of a list in increasing order, each of them once. -/
noncomputable def form (l : List Tuple) : List Tuple := joined 12 (strands l)

theorem form_right (l : List Tuple) : Ordered (form l) ∧ ∀ m, m ∈ form l ↔ m ∈ l :=
  have ⟨ordered, mem⟩ := strands_right l
  have ⟨h, k⟩ := joined_right 12 _ ordered
  ⟨h, fun m => (k m).trans (mem m)⟩

/-! ### Values that are calculated at once -/

/-- Calculate a part of a tuple, then go on. -/
noncomputable def settle {α : Type} (a : Atom) (f : Atom → α) : α :=
  a.rec (fun i => integer i fun i => f (.int i))
    (fun q => integer q.num fun n => natural q.den fun d => f (.ratio (mkRat n d)))
    (fun b => if% b then f (.bit true) else f (.bit false)) fun w => f (.word w)

theorem settle_eq {α : Type} (a : Atom) (f : Atom → α) : settle a f = f a := by
  cases a with
  | int i => exact integer_eq i fun i => f (.int i)
  | ratio q =>
    show integer q.num (fun n => natural q.den fun d => f (.ratio (mkRat n d))) = _
    rw [integer_eq, natural_eq, Rat.mkRat_self]
  | bit b => cases b <;> rfl
  | word w => rfl

/-- Calculate a list up to its end, then go on. `each` calculates an element. -/
noncomputable def spine {α β : Type} (each : β → (β → α) → α) (l : List β) (f : List β → α) : α :=
  l.rec (fun f => f []) (fun x _ go f => each x fun x => go fun l => f (x :: l)) f

theorem spine_eq {α β : Type} {each : β → (β → α) → α} (h : ∀ x f, each x f = f x) :
    (l : List β) → (f : List β → α) → spine each l f = f l
  | [], _ => rfl
  | x :: l, _ => (h x _).trans (spine_eq h l _)

/-- The set of the tuples in a list. -/
noncomputable def made (l : List Tuple) : Option Value :=
  spine (fun m go => go m) (form l) fun ms => some (.set ms)

theorem made_eq (l : List Tuple) : made l = some (.set (form l)) :=
  spine_eq (fun _ _ => rfl) _ _

/-- The only set with the members of a list. -/
theorem collected {p : Tuple → Prop} {l : List Tuple} (h : ∀ m, m ∈ l ↔ p m) :
    the (Collects p) = made l :=
  have ⟨ordered, mem⟩ := form_right l
  have right : Collects p (.set (form l)) := ⟨_, rfl, ordered, fun m => (mem m).trans (h m)⟩
  (the_eq right fun _ k => k.unique right).trans (made_eq l).symm

/-! ### Membership -/

/-- Whether two parts of tuples are the same. -/
noncomputable def sameParts (a b : Atom) : Bool :=
  a.rec (fun i => b.rec (fun j => Int.beq' i j) (fun _ => false) (fun _ => false) fun _ => false)
    (fun p => b.rec (fun _ => false)
      (fun q => if% Int.beq' p.num q.num then Nat.beq p.den q.den else false)
      (fun _ => false) fun _ => false)
    (fun x => b.rec (fun _ => false) (fun _ => false)
      (fun y => if% x then y else if% y then false else true) fun _ => false)
    fun v => b.rec (fun _ => false) (fun _ => false) (fun _ => false) fun w => Nat.beq v w

/-- Whether two lists are the same. `same` compares two elements. -/
noncomputable def sameLists {α : Type} (same : α → α → Bool) (a : List α) : List α → Bool :=
  a.rec (fun b => b.rec true fun _ _ _ => false) fun x _ go b =>
    b.rec false fun y b _ => if% same x y then go b else false

/-- Whether an element is in a list. `same` compares two elements. -/
noncomputable def among {α : Type} (same : α → α → Bool) (x : α) (l : List α) : Bool :=
  l.rec false fun y _ rest => if% same x y then true else rest

/-- Whether a tuple is a member. -/
noncomputable def has (m : Tuple) (s : List Tuple) : Bool := among (sameLists sameParts) m s

theorem sameParts_self (a : Atom) : sameParts a a = true := by
  cases a with
  | int i => exact (Iff.of_eq (Int.beq'_eq i i)).mpr rfl
  | ratio p =>
    show (if% Int.beq' p.num p.num then Nat.beq p.den p.den else false) = true
    rw [(Int.beq'_eq _ _).mpr rfl]
    exact Nat.beq_refl _
  | bit x => cases x <;> rfl
  | word w => exact Nat.beq_refl w

theorem sameParts_eq {a b : Atom} (h : sameParts a b = true) : a = b := by
  cases a <;> cases b <;> try exact absurd h Bool.false_ne_true
  · exact congrArg _ ((Int.beq'_eq _ _).mp h)
  · next p q =>
    change (if% Int.beq' p.num q.num then Nat.beq p.den q.den else false) = true at h
    cases e : Int.beq' p.num q.num with
    | true =>
      rw [e] at h
      exact congrArg _ (Rat.ext ((Int.beq'_eq _ _).mp e) (Nat.eq_of_beq_eq_true h))
    | false => rw [e] at h; exact absurd h Bool.false_ne_true
  · next x y => cases x <;> cases y <;> first | rfl | exact absurd h Bool.false_ne_true
  · exact congrArg _ (Nat.eq_of_beq_eq_true h)

theorem sameParts_iff (a b : Atom) : sameParts a b = true ↔ a = b :=
  ⟨sameParts_eq, fun h => h ▸ sameParts_self a⟩

section
variable {α : Type} {same : α → α → Bool} (h : ∀ x y, same x y = true ↔ x = y)
include h

theorem sameLists_iff : (a b : List α) → (sameLists same a b = true ↔ a = b)
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ | _ :: _, [] => ⟨nofun, nofun⟩
  | x :: a, y :: b => by
    show (if% same x y then sameLists same a b else false) = true ↔ _
    rw [List.cons.injEq, ← h, ← sameLists_iff a b]
    cases same x y <;> simp

theorem among_iff (x : α) : (l : List α) → (among same x l = true ↔ x ∈ l)
  | [] => ⟨nofun, nofun⟩
  | y :: l => by
    show (if% same x y then true else among same x l) = true ↔ _
    rw [List.mem_cons, ← h, ← among_iff x l]
    cases same x y <;> simp

end

theorem has_iff (m : Tuple) (s : List Tuple) : has m s = true ↔ m ∈ s :=
  among_iff (sameLists_iff sameParts_iff) m s

theorem has_eq (m : Tuple) (s : List Tuple) : has m s = decide (m ∈ s) :=
  (decided (has_iff m s).symm).symm

/-! ### Operators -/

/-- The values as parts of a tuple, if all of them are single. -/
noncomputable def parts (vs : List Value) : Option Tuple :=
  vs.rec (some []) fun v _ rest => rest.rec none fun m =>
    v.rec (fun i => some (.int i :: m)) (fun q => some (.ratio q :: m))
      (fun b => some (.bit b :: m)) (fun w => some (.word w :: m)) (fun _ => none) fun _ => none

theorem parts_cons (v : Value) (vs : List Value) :
    parts (v :: vs) = (parts vs).bind fun m => v.atom.map fun a => a :: m := by
  show Option.rec (motive := fun _ => Option Tuple) none _ (parts vs) = _
  cases parts vs with
  | none => rfl
  | some m => cases v <;> rfl

theorem parts_eq : (vs : List Value) → parts vs = vs.mapM Value.atom
  | [] => rfl
  | v :: vs => by
    rw [mapM_cons, parts_cons, parts_eq vs]
    cases v.atom <;> cases vs.mapM Value.atom <;> rfl

theorem atom_value (a : Atom) : a.value.atom = some a := by cases a <;> rfl

theorem value_atom {v : Value} {a : Atom} (h : v.atom = some a) : v = a.value := by
  cases v <;> cases h <;> rfl

theorem value_ne_set (a : Atom) (s : List Tuple) : a.value ≠ .set s := by
  intro h
  have := atom_value a
  rw [h] at this
  contradiction

theorem value_injective {a b : Atom} (h : a.value = b.value) : a = b :=
  Option.some.inj (by rw [← atom_value a, h, atom_value])

/-- Single values are the parts of exactly one tuple. -/
theorem parts_iff : (vs : List Value) → (m : Tuple) → (parts vs = some m ↔ vs = m.map Atom.value)
  | [], m => by cases m <;> simp [parts]
  | v :: vs, m => by
    have ih := parts_iff vs
    rw [parts_cons]
    constructor
    · intro h
      obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [List.map_cons, ← (ih n).mp hn, value_atom ha]
    · intro h
      cases m with
      | nil => contradiction
      | cons a m =>
        have ⟨e, h⟩ := List.cons.inj h
        rw [(ih m).mpr h, e, Option.bind_some, atom_value]
        rfl

/-- Go on with the members of a set. Other values give nothing. -/
noncomputable def ofSet {α : Type} (v : Value) (f : List Tuple → Option α) : Option α :=
  v.rec (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none) f

/-- Whether the values before the last one are a member of it. `f` puts the parts that stand before
all these values in front. -/
noncomputable def inside (vs : List Value) : (Tuple → Tuple) → Option Value :=
  vs.rec (fun _ => none) fun v rest go f =>
    v.rec (fun i => integer i fun i => go fun m => f (.int i :: m))
      (fun q => go fun m => f (.ratio q :: m)) (fun b => go fun m => f (.bit b :: m))
      (fun w => go fun m => f (.word w :: m)) (fun _ => none)
      fun s => rest.rec (some (.bit (has (f []) s))) fun _ _ _ => none

/-- The first of some single values and a set after them. -/
theorem first_part {v : Value} {vs : List Value} {m : Tuple} {s : List Tuple}
    (h : v :: vs = m.map Atom.value ++ [.set s]) : (m = [] ∧ v = .set s ∧ vs = []) ∨
      ∃ a n, m = a :: n ∧ v = a.value ∧ vs = n.map Atom.value ++ [.set s] :=
  match m, h with
  | [], h => .inl ⟨rfl, (List.cons.inj h).1, (List.cons.inj h).2⟩
  | a :: n, h => .inr ⟨a, n, rfl, (List.cons.inj h).1, (List.cons.inj h).2⟩

theorem inside_right : (vs : List Value) → (f : Tuple → Tuple) → inside vs f =
    the fun v => ∃ m s, vs = m.map Atom.value ++ [.set s] ∧ v = .bit (decide (f m ∈ s))
  | [], f => (the_none (by simp)).symm
  | v :: vs, f => by
    have single (a : Atom) (h : v = a.value) : inside (v :: vs) f =
        the fun v' => ∃ m s, v :: vs = m.map Atom.value ++ [.set s] ∧
          v' = .bit (decide (f m ∈ s)) := by
      have go : inside (v :: vs) f = inside vs fun m => f (a :: m) := by
        subst h
        cases a with
        | int i => exact integer_eq i fun i => inside vs fun m => f (.int i :: m)
        | _ => rfl
      rw [go, inside_right vs]
      refine congrArg the (funext fun u => propext ⟨?_, ?_⟩)
      · rintro ⟨m, s, rfl, hu⟩
        exact ⟨a :: m, s, by rw [h]; rfl, hu⟩
      · rintro ⟨m, s, e, hu⟩
        rcases first_part e with ⟨-, hv, -⟩ | ⟨b, n, rfl, hv, rest⟩
        · exact absurd (h.symm.trans hv) (value_ne_set a s)
        · cases value_injective (h.symm.trans hv)
          exact ⟨n, s, rest, hu⟩
    -- Another value can only be the set at the end.
    have other (no : v.atom = none) {m s} (e : v :: vs = m.map Atom.value ++ [.set s]) :
        m = [] ∧ v = .set s ∧ vs = [] := by
      refine (first_part e).resolve_right ?_
      rintro ⟨a, -, -, hv, -⟩
      rw [hv, atom_value] at no
      contradiction
    cases v with
    | int i => exact single (.int i) rfl
    | ratio q => exact single (.ratio q) rfl
    | bit b => exact single (.bit b) rfl
    | word w => exact single (.word w) rfl
    | tuple m =>
      refine (the_none ?_).symm
      rintro u ⟨m, s, e, -⟩
      exact absurd (other rfl e).2.1 nofun
    | set s =>
      cases vs with
      | nil =>
        refine Eq.trans (congrArg (some ∘ Value.bit) (has_eq (f []) s)) (Eq.symm ?_)
        refine the_eq ⟨[], s, rfl, rfl⟩ ?_
        rintro u ⟨m, t, e, rfl⟩
        obtain ⟨rfl, ⟨⟩, -⟩ := other rfl e
        rfl
      | cons u vs =>
        refine (the_none ?_).symm
        rintro u ⟨m, t, e, -⟩
        exact absurd (other rfl e).2.2 nofun

/-- The values are the sets `ss`. -/
theorem sets_cons {v : Value} {vs : List Value} {ss : List (List Tuple)} :
    v :: vs = ss.map .set ↔ ∃ s ts, v = .set s ∧ vs = ts.map .set ∧ ss = s :: ts := by
  cases ss with
  | nil => simp
  | cons s ss => simp

/-- The members of some sets, one set after another. -/
noncomputable def together (vs : List Value) : Option (List Tuple) :=
  vs.rec (some []) fun v _ rest => ofSet v fun s => rest.rec none fun t => some (s ++ t)

theorem together_none : (vs : List Value) → together vs = none → ∀ ss, vs ≠ List.map .set ss
  | v :: vs, h, ss, e => by
    obtain ⟨s, ts, rfl, e, -⟩ := sets_cons.mp e
    have step : together (.set s :: vs) = (together vs).rec none fun t => some (s ++ t) := rfl
    cases k : together vs with
    | none => exact together_none vs k ts e
    | some t => rw [step, k] at h; contradiction

theorem together_some : (vs : List Value) → (l : List Tuple) → together vs = some l →
    ∃ ss, vs = List.map .set ss ∧ l = ss.flatten
  | [], l, h => by cases h; exact ⟨[], rfl, rfl⟩
  | v :: vs, l, h => by
    cases v with
    | set s =>
      have step : together (.set s :: vs) = (together vs).rec none fun t => some (s ++ t) := rfl
      cases k : together vs with
      | none => rw [step, k] at h; contradiction
      | some t =>
        rw [step, k] at h
        cases h
        obtain ⟨ss, rfl, rfl⟩ := together_some vs t k
        exact ⟨s :: ss, rfl, rfl⟩
    | _ => contradiction

/-- The elements of a list that pass a test. -/
noncomputable def keep (p : Tuple → Bool) (l : List Tuple) : List Tuple :=
  l.rec [] fun m _ rest => if% p m then m :: rest else rest

theorem keep_eq (p : Tuple → Bool) : (l : List Tuple) → keep p l = l.filter p
  | [] => rfl
  | m :: l => by
    show (if% p m then m :: keep p l else keep p l) = _
    rw [List.filter_cons, keep_eq p l]
    cases p m <;> rfl

/-- The members of the first set that are in all others. -/
noncomputable def shared (vs : List Value) (s : List Tuple) : Option (List Tuple) :=
  vs.rec (some s) fun v _ rest => ofSet v fun t => rest.rec none fun l => some (keep (has · t) l)

theorem shared_none : (vs : List Value) → (s : List Tuple) → shared vs s = none →
    ∀ ss, vs ≠ List.map .set ss
  | v :: vs, s, h, ss, e => by
    obtain ⟨t, ts, rfl, e, -⟩ := sets_cons.mp e
    have step : shared (.set t :: vs) s =
      (shared vs s).rec none fun l => some (keep (has · t) l) := rfl
    cases k : shared vs s with
    | none => exact shared_none vs s k ts e
    | some l => rw [step, k] at h; contradiction

theorem shared_some : (vs : List Value) → (s l : List Tuple) → shared vs s = some l →
    ∃ ss, vs = List.map .set ss ∧ ∀ m, m ∈ l ↔ m ∈ s ∧ ∀ t ∈ ss, m ∈ t
  | [], s, l, h => by cases h; exact ⟨[], rfl, by simp⟩
  | v :: vs, s, l, h => by
    cases v with
    | set t =>
      have step : shared (.set t :: vs) s =
        (shared vs s).rec none fun l => some (keep (has · t) l) := rfl
      cases k : shared vs s with
      | none => rw [step, k] at h; contradiction
      | some l' =>
        rw [step, k] at h
        cases h
        obtain ⟨ss, rfl, mem⟩ := shared_some vs s l' k
        refine ⟨t :: ss, rfl, fun m => ?_⟩
        rw [keep_eq, List.mem_filter, mem, has_iff, List.forall_mem_cons]
        exact ⟨fun ⟨⟨h, k⟩, i⟩ => ⟨h, i, k⟩, fun ⟨h, i, k⟩ => ⟨⟨h, k⟩, i⟩⟩
    | _ => contradiction

/-- The number of elements, added to `n`. -/
noncomputable def count (l : List Tuple) : Nat → Nat :=
  l.rec (fun n => n) fun _ _ go n => natural (Nat.succ n) go

theorem count_eq : (l : List Tuple) → (n : Nat) → count l n = n + l.length
  | [], _ => rfl
  | m :: l, n => by
    show natural (n + 1) (count l) = _
    rw [natural_eq, count_eq l, List.length_cons]
    omega

/-! ### Values that differ -/

/-- Whether two values are the same. -/
noncomputable def equal (v : Value) : Value → Bool :=
  v.rec
    (fun i w => w.rec (fun j => Int.beq' i j) (fun _ => false) (fun _ => false) (fun _ => false)
      (fun _ => false) fun _ => false)
    (fun p w => w.rec (fun _ => false) (fun q => sameParts (.ratio p) (.ratio q)) (fun _ => false)
      (fun _ => false) (fun _ => false) fun _ => false)
    (fun x w => w.rec (fun _ => false) (fun _ => false) (fun y => sameParts (.bit x) (.bit y))
      (fun _ => false) (fun _ => false) fun _ => false)
    (fun x w => w.rec (fun _ => false) (fun _ => false) (fun _ => false) (fun y => Nat.beq x y)
      (fun _ => false) fun _ => false)
    (fun m w => w.rec (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false)
      (fun n => sameLists sameParts m n) fun _ => false)
    fun s w => w.rec (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false)
      (fun _ => false) fun t => sameLists (sameLists sameParts) s t

theorem equal_iff (v w : Value) : equal v w = true ↔ v = w := by
  have tuples := sameLists_iff sameParts_iff
  have single (a b : Atom) : sameParts a b = true ↔ a.value = b.value :=
    (sameParts_iff a b).trans ⟨congrArg _, value_injective⟩
  cases v <;> cases w <;> try exact iff_of_false Bool.false_ne_true (fun h => nomatch h)
  · exact (Iff.of_eq (Int.beq'_eq _ _)).trans ⟨congrArg _, Value.int.inj⟩
  · exact single (.ratio _) (.ratio _)
  · exact single (.bit _) (.bit _)
  · exact single (.word _) (.word _)
  · exact (tuples _ _).trans ⟨congrArg _, Value.tuple.inj⟩
  · exact (sameLists_iff tuples _ _).trans ⟨congrArg _, Value.set.inj⟩

/-- Compare each value with all that come after it. -/
noncomputable def pairs (vs : List Value) : Bool :=
  vs.rec true fun v vs rest => if% among equal v vs then false else rest

theorem pairs_iff : (vs : List Value) → (pairs vs = true ↔ vs.Nodup)
  | [] => iff_of_true rfl .nil
  | v :: vs => by
    show (if% among equal v vs then false else pairs vs) = true ↔ _
    rw [List.nodup_cons, ← among_iff equal_iff, ← pairs_iff vs]
    cases among equal v vs <;> simp

/-- Whether the values differ from each other. Many single values are put in order. If this list
has as many members, no value is there twice. -/
noncomputable def differ (vs : List Value) : Bool :=
  natural vs.length fun n => if% Nat.ble n 16 then pairs vs else
    (parts vs).rec (pairs vs) fun m => Nat.beq (count (form (m.map fun a => [a])) 0) n

/-- A list with the elements of a list that is as long and has no element twice. -/
theorem nodup_of_length {α : Type} [DecidableEq α] : {a b : List α} → a.Nodup → a ⊆ b →
    b.length ≤ a.length → b.Nodup
  | _, [], _, _, _ => .nil
  | a, x :: b, ha, sub, len => by
    have rest {c : List α} (hc : c ⊆ x :: b) (no : x ∉ c) : c ⊆ b := fun m hm =>
      (List.mem_cons.mp (hc hm)).resolve_left fun e => no (e ▸ hm)
    have len' := List.length_cons ▸ len
    refine List.nodup_cons.mpr ⟨fun hx => ?_, nodup_of_length (ha.erase x)
      (rest (fun _ m => sub (List.mem_of_mem_erase m)) ha.not_mem_erase) ?_⟩
    · have := ha.length_le_of_subset fun m hm =>
        (List.mem_cons.mp (sub hm)).elim (fun e => e ▸ hx) id
      omega
    · have := List.le_length_erase (l := a) (a := x)
      omega

theorem form_length (l : List Tuple) : (form l).length = l.length ↔ l.Nodup := by
  have ⟨ordered, mem⟩ := form_right l
  refine ⟨fun h => nodup_of_length ordered.nodup (fun m => (mem m).mp) (Nat.le_of_eq h.symm),
    fun h => Nat.le_antisymm ?_ ?_⟩
  · exact ordered.nodup.length_le_of_subset fun m => (mem m).mp
  · exact h.length_le_of_subset fun m => (mem m).mpr

theorem differ_iff (vs : List Value) : differ vs = true ↔ vs.Nodup := by
  unfold differ
  rw [natural_eq]
  cases Nat.ble vs.length 16 with
  | true => exact pairs_iff vs
  | false =>
    cases e : parts vs with
    | none => exact pairs_iff vs
    | some m =>
      rw [(parts_iff vs m).mp e]
      have single {β : Type} (f : Atom → β) (hf : ∀ a b, f a = f b → a = b) :
          (m.map f).Nodup ↔ m.Nodup := List.pairwise_map.trans
        ⟨fun h => h.imp fun h e => h (congrArg f e), fun h => h.imp fun h e => h (hf _ _ e)⟩
      have ones := single (fun a => [a]) fun a b h => (List.cons.inj h).1
      rw [single Atom.value fun a b h => value_injective h, ← ones, ← form_length, List.length_map,
        List.length_map]
      show Nat.beq (count _ 0) _ = true ↔ _
      rw [count_eq, Nat.zero_add]
      exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

/-- The same values, each of them once. -/
noncomputable def apart (vs : List Value) : List Value :=
  if% differ vs then vs else Bounds.once vs

theorem apart_nodup (vs : List Value) : (apart vs).Nodup := by
  unfold apart
  cases h : differ vs with
  | true => exact (differ_iff vs).mp h
  | false => exact Bounds.nodup_once vs

theorem mem_apart {v : Value} {vs : List Value} : v ∈ apart vs ↔ v ∈ vs := by
  unfold apart
  cases differ vs with
  | true => rfl
  | false => exact Bounds.mem_once

/-! ### Operators that compare values

They have the same values as in `Problema.General`, but the kernels need fewer steps. -/

noncomputable def table (fs : List Fun) (rs : List (List Value)) : Fun :=
  fun r => (values fs r).map fun vs => .bit (among (sameLists equal) vs rs)

theorem table_eq : table = General.table := by
  funext fs rs r
  unfold table General.table
  refine congrArg (fun f => (values fs r).map f) (funext fun vs => congrArg Value.bit ?_)
  exact (decided (among_iff (sameLists_iff equal_iff) vs rs).symm).symm

/-- An operator with its word. -/
noncomputable def quick (w : Nat) (op : List Fun → Option Fun) : List Fun → Option Fun :=
  if w = w!"eq" then binary (strict fun a b => some (.bit (equal a b)))
  else if w = w!"ne" then binary (strict fun a b => some (.bit !(equal a b)))
  else if w = w!"distinct" then fun fs => some fun r => (values fs r).map fun vs => .bit (differ vs)
  else op

theorem quick_eq {w : Nat} {op : List Fun → Option Fun}
    (h : General.operators.lookup w = some op) : quick w op = op := by
  have same (a b : Value) : equal a b = decide (a = b) := (decided (equal_iff a b).symm).symm
  unfold quick
  split
  · next e => subst e; cases h; simp only [same]
  · split
    · next e => subst e; cases h; simp only [same]
    · split
      · next e =>
        subst e; cases h
        refine funext fun fs => congrArg some (funext fun r => ?_)
        exact congrArg (fun f => (values fs r).map f)
          (funext fun vs => congrArg Value.bit (decided (differ_iff vs).symm).symm)
      · rfl

/-! ### Operators on sets -/

/-- Whether all members of `s` are in `t`. -/
noncomputable def inner (s t : List Tuple) : Bool :=
  s.rec true fun m _ rest => if% has m t then rest else false

theorem inner_iff : (s t : List Tuple) → (inner s t = true ↔ ∀ m ∈ s, m ∈ t)
  | [], t => ⟨fun _ => nofun, fun _ => rfl⟩
  | m :: s, t => by
    show (if% has m t then inner s t else false) = true ↔ _
    rw [List.forall_mem_cons, ← has_iff, ← inner_iff s t]
    cases has m t <;> simp

/-- All tuples, each of them calculated, if they are defined. Then go on. -/
noncomputable def every (l : List (Option Tuple)) : (List Tuple → Option Value) → Option Value :=
  l.rec (fun f => f []) fun m _ go f =>
    m.rec none fun m => spine settle m fun m => go fun l => f (m :: l)

theorem every_none : (l : List (Option Tuple)) → none ∈ l → ∀ f, every l f = none
  | none :: _, _, _ => rfl
  | some _ :: l, h, _ => (spine_eq settle_eq _ _).trans
      (every_none l ((List.mem_cons.mp h).resolve_left nofun) _)

theorem every_some : (l : List Tuple) → (f : List Tuple → Option Value) →
    every (l.map some) f = f l
  | [], _ => rfl
  | _ :: l, _ => (spine_eq settle_eq _ _).trans (every_some l _)

/-- The set of the tuples in a list, if all of them are defined. -/
noncomputable def gathered (l : List (Option Tuple)) : Option Value := every l made

theorem all_some : (l : List (Option Tuple)) → none ∉ l → ∃ ms : List Tuple, l = ms.map some
  | [], _ => ⟨[], rfl⟩
  | none :: l, h => absurd (.head _) h
  | some m :: l, h =>
    have ⟨ms, e⟩ := all_some l fun k => h (.tail _ k)
    ⟨m :: ms, by rw [e]; rfl⟩

theorem gathered_right (l : List (Option Tuple)) {p : Prop} {q : Tuple → Prop}
    (hp : p ↔ none ∉ l) (hq : ∀ m, q m ↔ some m ∈ l) :
    gathered l = the fun v => p ∧ Collects q v := by
  by_cases h : none ∈ l
  · exact (every_none l h _).trans (the_none fun v k => hp.mp k.1 h).symm
  · obtain ⟨ms, rfl⟩ := all_some l h
    refine (every_some ms made).trans (Eq.trans ?_ (congrArg the (funext fun v =>
      propext ⟨fun k => ⟨hp.mpr h, k⟩, fun k => k.2⟩)))
    exact (collected fun m => by simp [hq]).symm

/-- The operators on sets as they are calculated. -/
noncomputable def operators : List (Nat × (List Value → Option Value)) := [
  (w!"tuple", fun vs => (parts vs).map .tuple),
  (w!"set", fun vs => gathered (vs.map Value.member)),
  (w!"in", fun vs => inside vs id),
  (w!"size", fun | [.set s] => some (.int (count s 0)) | _ => none),
  (w!"subset", fun | [.set s, .set t] => some (.bit (inner s t)) | _ => none),
  (w!"union", fun vs => (together vs).bind made),
  (w!"intersection", fun
    | .set s :: vs => (shared vs s).bind made
    | _ => none),
  (w!"difference", fun
    | [.set s, .set t] => made (keep (fun m => !has m t) s)
    | _ => none)]

theorem sets_injective {a b : List (List Tuple)} (h : List.map Value.set a = List.map .set b) :
    a = b :=
  (List.map_inj_right fun _ _ => Value.set.inj).mp h

/-- The operators on sets have the values that `relations` describes. -/
theorem operators_right {w : Nat} {g} (h : operators.lookup w = some g) :
    ∃ p, relations.lookup w = some p ∧ ∀ vs, the (p vs) = g vs := by
  refine lookup_pair (R := fun g p => ∀ vs, the (p vs) = g vs) operators relations rfl ?_ h
  simp only [operators, relations, List.zip_cons_cons, List.zip_nil_right, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro vs
  · cases e : parts vs with
    | none =>
      refine the_none ?_
      rintro v ⟨m, h, -⟩
      rw [(parts_iff vs m).mpr h] at e
      contradiction
    | some m =>
      refine the_eq ⟨m, (parts_iff vs m).mp e, rfl⟩ ?_
      rintro w ⟨n, h, rfl⟩
      rw [(parts_iff vs n).mpr h] at e
      cases e
      rfl
  · refine Eq.trans (congrArg the (funext fun v => propext ⟨?_, ?_⟩))
      (gathered_right _ Iff.rfl fun m => Iff.rfl).symm
    · rintro ⟨ms, h, k⟩
      rw [h]
      exact ⟨by simp, by simpa using k⟩
    · rintro ⟨h, k⟩
      obtain ⟨ms, e⟩ := all_some _ h
      rw [e] at k
      exact ⟨ms, e, by simpa using k⟩
  · exact (inside_right vs id).symm
  · split
    · next s =>
      rw [count_eq, Nat.zero_add]
      exact the_eq ⟨s, rfl, rfl⟩ (by rintro _ ⟨_, ⟨⟩, rfl⟩; rfl)
    · next no => exact the_none (by rintro _ ⟨s, rfl, -⟩; exact no s rfl)
  · split
    · next s t =>
      refine (the_eq ⟨s, t, rfl, rfl⟩ (by rintro _ ⟨_, _, ⟨⟩, rfl⟩; rfl)).trans ?_
      exact congrArg (some ∘ Value.bit) (decided (inner_iff s t).symm)
    · next no => exact the_none (by rintro _ ⟨s, t, rfl, -⟩; exact no s t rfl)
  · cases e : together vs with
    | none => exact the_none (by rintro _ ⟨ss, h, -⟩; exact together_none vs e ss h)
    | some l =>
      obtain ⟨ss, rfl, rfl⟩ := together_some vs l e
      refine Eq.trans (congrArg the (funext fun v => propext ⟨?_, fun h => ⟨ss, rfl, h⟩⟩))
        (collected fun m => List.mem_flatten)
      rintro ⟨ts, h, k⟩
      rwa [sets_injective h]
  · split
    · next s vs =>
      cases e : shared vs s with
      | none =>
        refine the_none ?_
        rintro _ ⟨t, ss, h, -⟩
        exact shared_none vs s e ss (List.cons.inj h).2
      | some l =>
        obtain ⟨ss, rfl, mem⟩ := shared_some vs s l e
        refine Eq.trans (congrArg the (funext fun v => propext ⟨?_, fun h => ⟨s, ss, rfl, h⟩⟩))
          (collected mem)
        rintro ⟨t, ts, h, k⟩
        have ⟨e, rest⟩ := List.cons.inj h
        cases e
        rwa [sets_injective rest]
    · next no => exact the_none (by rintro _ ⟨s, ss, rfl, -⟩; exact no s _ rfl)
  · split
    · next s t =>
      refine Eq.trans (congrArg the (funext fun v => propext ⟨?_, fun h => ⟨s, t, rfl, h⟩⟩))
        (collected fun m => ?_)
      · rintro ⟨_, _, ⟨⟩, k⟩; exact k
      · rw [keep_eq, List.mem_filter, has_eq]; simp
    · next no => exact the_none (by rintro _ ⟨s, t, rfl, -⟩; exact no s t rfl)

theorem operators_none {w : Nat} (h : operators.lookup w = none) : relations.lookup w = none := by
  cases e : relations.lookup w with
  | none => rfl
  | some p =>
    obtain ⟨g, k, -⟩ := lookup_pair (R := fun _ _ => True) relations operators rfl
      (fun _ _ => trivial) e
    rw [h] at k
    contradiction

/-! ### Questions about solutions -/

/-- The set of the tuples `e` at all solutions, from a list of them. -/
theorem gathered_listed {s : Env → Prop} {e : Env → Option Tuple} {xs : List Env}
    (h : Complete s xs) : the (Gathered s e) = gathered (xs.map e) :=
  (gathered_right _ (by simp [h.2]) (by simp [h.2])).symm

/-! ### All subsets -/

/-- The tuples with one part from each list. -/
noncomputable def tuples (ls : List (List Atom)) : List Tuple :=
  ls.rec [[]] fun l _ rest => l.flatMap fun a => rest.map (a :: ·)

/-- One value from each of the domains, if these are lists. -/
theorem mem_tuples {r : Env} : (vss : List (List Value)) → (Ds : List (Env → Value → Prop)) →
    vss.length = Ds.length → (∀ p ∈ vss.zip Ds, ∀ v, v ∈ p.1 ↔ p.2 r v) → ∀ m : Tuple,
    m ∈ tuples (vss.map (List.filterMap Value.atom)) ↔ Across Ds r m
  | [], [], _, _, m => by cases m <;> simp [tuples, Across]
  | vs :: vss, D :: Ds, len, h, m => by
    have ih := mem_tuples (r := r) vss Ds (Nat.succ.inj len) fun p hp => h p (.tail _ hp)
    have mem : ∀ v, v ∈ vs ↔ D r v := h _ (.head _)
    show m ∈ List.flatMap _ _ ↔ _
    rw [List.mem_flatMap]
    cases m with
    | nil => simp [Across]
    | cons a m =>
      rw [Across, ← ih, ← mem]
      simp only [List.mem_filterMap, List.mem_map, List.cons.injEq]
      constructor
      · rintro ⟨b, ⟨v, hv, hb⟩, m, hm, rfl, rfl⟩
        exact ⟨value_atom hb ▸ hv, hm⟩
      · rintro ⟨hv, hm⟩
        exact ⟨a, ⟨_, hv, atom_value a⟩, m, hm, rfl, rfl⟩

/-- All subsets of the tuples in a list, then the values in `rest`. `m` are members that all these
sets have after those from the list, which stand in reverse order. -/
noncomputable def choices (l : List Tuple) : List Tuple → List Value → List Value :=
  l.rec (fun m rest => .set m :: rest) fun x _ go m rest => go m (go (x :: m) rest)

/-- A list in increasing order can only have the greatest tuple `x` as its last member. -/
theorem greatest {x : Tuple} {l : List Tuple} (h : ∀ y ∈ l, Before y x) : (s : List Tuple) →
    Ordered s → (∀ y ∈ s, y ∈ x :: l) →
    (∀ y ∈ s, y ∈ l) ∨ ∃ t, s = t ++ [x] ∧ Ordered t ∧ ∀ y ∈ t, y ∈ l
  | [], _, _ => .inl nofun
  | y :: s, hs, all => by
    have ⟨hy, hs⟩ := List.pairwise_cons.mp hs
    have ⟨first, all⟩ := List.forall_mem_cons.mp all
    rcases List.mem_cons.mp first with rfl | first
    · cases s with
      | nil => exact .inr ⟨[], rfl, .nil, nofun⟩
      | cons z s =>
        have hz := hy z (.head _)
        rcases List.mem_cons.mp (all z (.head _)) with rfl | k
        · exact absurd hz (before_irrefl _)
        · exact absurd (before_trans hz (h z k)) (before_irrefl _)
    · rcases greatest h s hs all with k | ⟨t, rfl, ht, k⟩
      · exact .inl (List.forall_mem_cons.mpr ⟨first, k⟩)
      · exact .inr ⟨y :: t, rfl, List.pairwise_cons.mpr
          ⟨fun z hz => hy z (List.mem_append_left _ hz), ht⟩, List.forall_mem_cons.mpr ⟨first, k⟩⟩

/-- `choices` gives each set of tuples from the list once, with the members `m` after them, and
then `rest`. The list stands in decreasing order. -/
theorem choices_right : (l m : List Tuple) → (rest : List Value) →
    l.Pairwise (fun a b => Before b a) →
    (∀ v, v ∈ choices l m rest ↔
      (∃ s, v = .set (s ++ m) ∧ Ordered s ∧ ∀ y ∈ s, y ∈ l) ∨ v ∈ rest) ∧
    (rest.Nodup → (∀ s, (∀ y ∈ s, y ∈ l) → .set (s ++ m) ∉ rest) → (choices l m rest).Nodup)
  | [], m, rest, _ => by
    refine ⟨fun v => List.mem_cons.trans (or_congr_left ⟨fun h => ⟨[], h, .nil, nofun⟩, ?_⟩),
      fun once new => List.nodup_cons.mpr ⟨new [] nofun, once⟩⟩
    rintro ⟨s, h, -, none⟩
    cases s with
    | nil => exact h
    | cons y s => exact nomatch none y (.head _)
  | x :: l, m, rest, h => by
    have ⟨last, h⟩ := List.pairwise_cons.mp h
    have ⟨mem, once⟩ := choices_right l (x :: m) rest h
    have ⟨mem', once'⟩ := choices_right l m (choices l (x :: m) rest) h
    have all {s : List Tuple} (h : ∀ y ∈ s, y ∈ l) : ∀ y ∈ s ++ [x], y ∈ x :: l :=
      fun y hy => (List.mem_append.mp hy).elim (fun hy => .tail _ (h y hy)) fun hy =>
        List.mem_singleton.mp hy ▸ .head _
    refine ⟨fun v => (mem' v).trans ?_,
      fun hr new => once' (once hr fun s hs k => ?_) fun s hs k => ?_⟩
    · rw [mem]
      constructor
      · rintro (⟨s, rfl, hs, k⟩ | ⟨s, rfl, hs, k⟩ | hv)
        · exact .inl ⟨s, rfl, hs, fun y hy => .tail _ (k y hy)⟩
        · refine .inl ⟨s ++ [x], congrArg _ (List.append_cons s x m), ?_, all k⟩
          exact List.pairwise_append.mpr ⟨hs, List.pairwise_singleton _ _, fun y hy z hz =>
            List.mem_singleton.mp hz ▸ last y (k y hy)⟩
        · exact .inr hv
      · rintro (⟨s, rfl, hs, k⟩ | hv)
        · rcases greatest last s hs k with k | ⟨t, rfl, ht, k⟩
          · exact .inl ⟨s, rfl, hs, k⟩
          · exact .inr (.inl ⟨t, congrArg _ (List.append_cons t x m).symm, ht, k⟩)
        · exact .inr (.inr hv)
    · rw [List.append_cons] at k
      exact new _ (all hs) k
    · rcases (mem _).mp k with ⟨t, e, -⟩ | k
      · rw [List.append_cons] at e
        cases (List.append_inj' (Value.set.inj e) rfl).1
        exact before_irrefl _ (last x (hs x (List.mem_append_right _ (.head _))))
      · exact new s (fun y hy => .tail _ (hs y hy)) k

/-- All sets of tuples with one part from each list. -/
noncomputable def subsets (vss : List (List Value)) : List Value :=
  spine (spine settle) (form (tuples (vss.map (List.filterMap Value.atom)))) fun l =>
    spine (fun m go => go m) l.reverse fun l => choices l [] []

theorem subsets_right {r : Env} {vss : List (List Value)} {Ds : List (Env → Value → Prop)}
    (len : vss.length = Ds.length) (h : ∀ p ∈ vss.zip Ds, ∀ v, v ∈ p.1 ↔ p.2 r v) :
    (subsets vss).Nodup ∧ ∀ v, v ∈ subsets vss ↔
      ∃ ms, v = .set ms ∧ Ordered ms ∧ ∀ m ∈ ms, Across Ds r m := by
  have ⟨ordered, mem⟩ := form_right (tuples (vss.map (List.filterMap Value.atom)))
  have ⟨mem', once⟩ := choices_right (form (tuples (vss.map (List.filterMap Value.atom)))).reverse
    [] [] (List.pairwise_reverse.mpr ordered)
  rw [subsets, spine_eq (fun m f => spine_eq settle_eq m f), spine_eq fun _ _ => rfl]
  refine ⟨once .nil fun _ _ => nofun, fun v => (mem' v).trans ?_⟩
  simp only [List.append_nil, List.mem_reverse, List.not_mem_nil, or_false, mem,
    mem_tuples vss Ds len h]

/-! ### The members of a set as values -/

/-- The single value in a tuple. -/
noncomputable def single (m : Tuple) : Option Value :=
  m.rec none fun a m _ => m.rec (some a.value) fun _ _ _ => none

theorem single_iff (m : Tuple) (v : Value) : single m = some v ↔ ∃ a, m = [a] ∧ v = a.value := by
  match m with
  | [] => exact ⟨nofun, by simp⟩
  | [a] => exact ⟨fun h => ⟨a, rfl, (Option.some.inj h).symm⟩, by rintro ⟨_, ⟨⟩, rfl⟩; rfl⟩
  | _ :: _ :: _ => exact ⟨nofun, by simp⟩

/-- The single values in a set, each of them once. -/
noncomputable def singles (v : Option Value) : List Value :=
  v.rec [] fun v => (ofSet v some).rec [] fun s => (form s).filterMap single

theorem singles_right (v : Option Value) : (singles v).Nodup ∧ ∀ u, u ∈ singles v ↔
    ∃ ms a, v = some (.set ms) ∧ [a] ∈ ms ∧ u = a.value := by
  match v with
  | none | some (.int _) | some (.ratio _) | some (.bit _) | some (.word _) | some (.tuple _) =>
    exact ⟨.nil, fun _ => ⟨nofun, by simp⟩⟩
  | some (.set ms) =>
    have ⟨ordered, mem⟩ := form_right ms
    constructor
    · refine ordered.nodup.filterMap single fun m n ne u hu w hw e => ne ?_
      obtain ⟨a, rfl, rfl⟩ := (single_iff m u).mp hu
      obtain ⟨b, rfl, h⟩ := (single_iff n w).mp hw
      rw [value_injective (e.trans h)]
    refine fun u => List.mem_filterMap.trans ⟨?_, ?_⟩
    · rintro ⟨m, hm, h⟩
      obtain ⟨a, rfl, k⟩ := (single_iff m u).mp h
      exact ⟨ms, a, rfl, (mem _).mp hm, k⟩
    · rintro ⟨_, a, ⟨⟩, hm, h⟩
      exact ⟨[a], (mem _).mpr hm, (single_iff _ u).mpr ⟨a, rfl, h⟩⟩

end Members

end Problema.General
