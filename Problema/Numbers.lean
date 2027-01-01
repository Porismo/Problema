import Problema.Irreducible
import Problema.Elimination
import Problema.PolynomialRoot

namespace Problema.Extension

open Lean.Grind

section
variable {F : Type} [Field F] [DecidableEq F] {m : List F}

/-- Adjoining a root of an irreducible polynomial gives a field. -/
@[implicit_reducible] def field (h : Irreducible m) : Field (Extension m) :=
  fieldOf inverse (by
      intro e
      have := congrArg (fun v : Extension m => v.coeff 0) e
      change (constant 0 : Extension m).coeff 0 = (constant 1 : Extension m).coeff 0 at this
      rw [coeff_constant _ _ h.1, coeff_constant _ _ h.1] at this
      exact Field.zero_ne_one (by simpa using this))
    (by change inverse (constant 0) = constant 0; rw [constant_zero]; exact inverse_zero)
    (fun a ne => by
      change mul a (inverse a) = constant 1
      exact inverse_correct h a (fun e => ne (e.trans constant_zero.symm)))
end

/- Evaluation of integer polynomials at an integer. -/
section
attribute [local instance] Ring.intCast

def value (f : List Int) (t : Int) : Int := f.foldr (fun a acc => a + t * acc) 0

private theorem act_value (t : Int) (f : List Int) :
    act f (constant 1 : Extension [-t]) = ⟨[value f t], rfl⟩ := by
  induction f with
  | nil => rfl
  | cons a f ih =>
    rw [act, ih]
    apply Subtype.ext
    simp only [add, scale, shift, constant, coeff, value, List.foldr_cons]
    simp
    grind

private theorem act_scaled (t c : Int) (f : List Int) :
    act f (⟨[c], rfl⟩ : Extension [-t]) = ⟨[c * value f t], rfl⟩ := by
  have : (⟨[c], rfl⟩ : Extension [-t]) = scale c (constant 1) := by
    apply Subtype.ext; simp [scale, constant]
  rw [this, act_scale, act_value]
  apply Subtype.ext; simp [scale]

theorem value_mul {f g h : List Int}
    (e : ∀ (m : List Int) (v : Extension m), act f v = act g (act h v)) (t : Int) :
    value f t = value g t * value h t := by
  have := e [-t] (constant 1)
  rw [act_value, act_value, act_scaled] at this
  have := congrArg (fun v : Extension [-t] => v.val) this
  simp only [List.cons.injEq, and_true] at this
  rw [this, Int.mul_comm]

/-- Signed divisors of a nonzero integer. -/
def divisors (n : Int) : List Int :=
  (PolynomialRoot.divisors n.natAbs).flatMap
    fun (d : Nat) => ([(d : Int), -(d : Int)] : List Int)

theorem mem_divisors {d n : Int} (h : d ∣ n) (ne : n ≠ 0) : d ∈ divisors n := by
  have dv : d.natAbs ∣ n.natAbs := Int.natAbs_dvd_natAbs.mpr h
  simp only [divisors, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨d.natAbs, PolynomialRoot.divisor_mem (by omega) dv, by omega⟩

/-- All lists that choose one entry from each list. -/
def tuples : List (List Int) → List (List Int)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (tuples rest).map (x :: ·)

theorem mem_tuples (v : List Int) (ls : List (List Int)) (len : v.length = ls.length)
    (h : ∀ p ∈ v.zip ls, p.1 ∈ p.2) : v ∈ tuples ls := by
  induction ls generalizing v with
  | nil => cases v <;> simp_all [tuples]
  | cons xs rest ih =>
    cases v with
    | nil => contradiction
    | cons x v =>
      simp only [tuples, List.mem_flatMap, List.mem_map]
      refine ⟨x, h (x, xs) (by simp), v, ih v (by simpa using len) fun p hp => h p ?_, rfl⟩
      simp [hp]

private def mulLinGo (a prev : Rat) : List Rat → List Rat
  | [] => [prev]
  | c :: cs => (prev - a * c) :: mulLinGo a c cs

/-- Multiply a polynomial `p` by `(x - a)` (lowest coefficient first). -/
private def mulLin (a : Rat) (p : List Rat) : List Rat := mulLinGo a 0 p

private theorem mulLinGo_length (a prev : Rat) (p : List Rat) :
    (mulLinGo a prev p).length = p.length + 1 := by
  induction p generalizing prev with
  | nil => rfl
  | cons c cs ih => simp [mulLinGo, ih]

private theorem eval_mulLinGo (x a prev : Rat) (p : List Rat) :
    PolynomialRoot.eval x (mulLinGo a prev p) = prev + (x - a) * PolynomialRoot.eval x p := by
  induction p generalizing prev with
  | nil => simp [mulLinGo, PolynomialRoot.eval]
  | cons c cs ih =>
    simp only [mulLinGo, PolynomialRoot.eval, ih c]
    grind

/-- Product `∏_{s ∈ xs} (x - s)` and denominator `∏_{s ∈ xs} (t - s)`. -/
private def lagrangeTerm (t : Rat) : List Int → List Rat × Rat
  | [] => ([1], 1)
  | s :: xs =>
    let r := lagrangeTerm t xs
    (mulLin (Rat.ofInt s) r.1, (t - Rat.ofInt s) * r.2)

private theorem lagrangeTerm_length (t : Rat) (xs : List Int) :
    (lagrangeTerm t xs).1.length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons s xs ih => simp [lagrangeTerm, mulLin, mulLinGo_length, ih]

private theorem eval_lagrangeTerm (x t : Rat) (xs : List Int) :
    PolynomialRoot.eval x (lagrangeTerm t xs).1 =
      xs.foldr (fun s acc => (x - Rat.ofInt s) * acc) 1 := by
  induction xs with
  | nil => simp [lagrangeTerm, PolynomialRoot.eval]; grind
  | cons s xs ih =>
    simp only [lagrangeTerm, mulLin, eval_mulLinGo, ih, List.foldr_cons, Rat.zero_add]

private theorem lagrangeTerm_den (t : Rat) (xs : List Int) :
    (lagrangeTerm t xs).2 = xs.foldr (fun s acc => (t - Rat.ofInt s) * acc) 1 := by
  induction xs with
  | nil => rfl
  | cons s xs ih => simp [lagrangeTerm, ih]

private theorem foldr_diff_zero {x : Rat} {xs : List Int} {s : Int} (h : s ∈ xs)
    (hx : x = Rat.ofInt s) : xs.foldr (fun r acc => (x - Rat.ofInt r) * acc) 1 = 0 := by
  induction xs with
  | nil => cases h
  | cons r xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · rw [hx]; grind
    · rw [ih h]; grind

private theorem foldr_diff_ne_zero {t : Int} {xs : List Int} (h : t ∉ xs) :
    xs.foldr (fun r acc => (Rat.ofInt t - Rat.ofInt r) * acc) 1 ≠ 0 := by
  induction xs with
  | nil => show (1 : Rat) ≠ 0; decide
  | cons r xs ih =>
    simp only [List.foldr_cons]
    have h1 : t ≠ r := fun e => h (e ▸ List.mem_cons_self ..)
    have h2 : t ∉ xs := fun m => h (List.mem_cons_of_mem _ m)
    have diff : Rat.ofInt t - Rat.ofInt r ≠ 0 := fun e =>
      h1 (Rat.intCast_inj.mp (show (t : Rat) = (r : Rat) by
        change Rat.ofInt t = Rat.ofInt r; grind))
    intro z
    exact (zero_product z).elim diff (ih h2)

/-- Build Lagrange basis polynomials using a list zipper (hoisted once per `ts`). -/
private def lagrangeGo (left : List Int) : List Int → Option (List (List Rat))
  | [] => some []
  | t :: right =>
    let r := lagrangeTerm (Rat.ofInt t) (left ++ right)
    if r.2 = 0 then none
    else (lagrangeGo (left ++ [t]) right).map fun rest => r.1.map (· * r.2⁻¹) :: rest

private def lagrangeBasis (ts : List Int) : Option (List (List Rat)) := lagrangeGo [] ts

private def polyAddScaled (c : Rat) : List Rat → List Rat → List Rat
  | [], ys => ys
  | x :: xs, [] => (c * x) :: polyAddScaled c xs []
  | x :: xs, y :: ys => (c * x + y) :: polyAddScaled c xs ys

private theorem polyAddScaled_length (c : Rat) (xs ys : List Rat) (h : xs.length = ys.length) :
    (polyAddScaled c xs ys).length = ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [polyAddScaled]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys => simp [polyAddScaled, ih ys (by simpa using h)]

private theorem eval_polyAddScaled (x c : Rat) (xs ys : List Rat) :
    PolynomialRoot.eval x (polyAddScaled c xs ys) =
      c * PolynomialRoot.eval x xs + PolynomialRoot.eval x ys := by
  induction xs generalizing ys with
  | nil => simp [polyAddScaled, PolynomialRoot.eval]; grind
  | cons a xs ih =>
    cases ys with
    | nil =>
      simp only [polyAddScaled, PolynomialRoot.eval, ih []]
      grind
    | cons b ys =>
      simp only [polyAddScaled, PolynomialRoot.eval, ih ys]
      grind

private theorem eval_scale (x s : Rat) (p : List Rat) :
    PolynomialRoot.eval x (p.map (· * s)) = PolynomialRoot.eval x p * s := by
  induction p with
  | nil => simp [PolynomialRoot.eval]
  | cons a p ih =>
    simp only [List.map_cons, PolynomialRoot.eval, ih]
    grind

private theorem eval_replicate_zero (x : Rat) (e : Nat) :
    PolynomialRoot.eval x (List.replicate e 0) = 0 := by
  induction e with
  | zero => rfl
  | succ e ih => simp [List.replicate_succ, PolynomialRoot.eval, ih]; grind

/-- Combine precomputed Lagrange basis with shifted values `y_i - t_i^e` in O(e²). -/
private def lagrangeCombine (e : Nat) : List (List Rat) → List Rat → List Int → List Rat
  | [], _, _ => List.replicate e 0
  | l :: ls, p :: ps, y :: ys =>
    polyAddScaled (Rat.ofInt y - p) l (lagrangeCombine e ls ps ys)
  | _, _, _ => List.replicate e 0

private theorem lagrangeGo_spec (left right : List Int) {basis : List (List Rat)}
    (hb : lagrangeGo left right = some basis) :
    right.Nodup ∧ (∀ x ∈ left, x ∉ right) ∧
      basis.length = right.length ∧
      (∀ l ∈ basis, l.length = left.length + right.length) ∧
      (∀ (ps : List Rat) (vs : List Int), ps.length = right.length → vs.length = right.length →
        (∀ s ∈ left, PolynomialRoot.eval (Rat.ofInt s)
          (lagrangeCombine (left.length + right.length) basis ps vs) = 0) ∧
        (∀ p ∈ right.zip (ps.zip vs),
          PolynomialRoot.eval (Rat.ofInt p.1)
            (lagrangeCombine (left.length + right.length) basis ps vs) =
            Rat.ofInt p.2.2 - p.2.1)) := by
  induction right generalizing left basis with
  | nil =>
    simp only [lagrangeGo, Option.some.injEq] at hb
    subst hb
    refine ⟨.nil, by simp, rfl, by simp, fun ps vs _ _ => ⟨fun s _ => ?_, by simp⟩⟩
    exact eval_replicate_zero _ _
  | cons t right ih =>
    unfold lagrangeGo at hb
    dsimp only at hb
    split at hb
    · cases hb
    · rename_i hd0
      cases hrest : lagrangeGo (left ++ [t]) right with
      | none => rw [hrest] at hb; cases hb
      | some rest =>
        rw [hrest, Option.map_some, Option.some.injEq] at hb
        subst hb
        obtain ⟨rnd, hdisj, rlen, rlens, reval⟩ := ih (left ++ [t]) hrest
        have ht_notin_lr : t ∉ left ++ right := fun hm =>
          hd0 ((lagrangeTerm_den (Rat.ofInt t) (left ++ right)).trans (foldr_diff_zero hm rfl))
        have ht_notin_left : t ∉ left := fun hm => ht_notin_lr (List.mem_append_left _ hm)
        have ht_notin_right : t ∉ right := fun hm => ht_notin_lr (List.mem_append_right _ hm)
        have hsum : (left ++ [t]).length + right.length = left.length + (t :: right).length := by
          simp; omega
        refine ⟨List.nodup_cons.mpr ⟨ht_notin_right, rnd⟩, ?_, by simp [rlen], ?_, ?_⟩
        · intro x hx hmem
          rcases List.mem_cons.mp hmem with rfl | hr
          · exact ht_notin_left hx
          · exact hdisj x (List.mem_append_left _ hx) hr
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | hr
          · rw [List.length_map, lagrangeTerm_length, List.length_append, List.length_cons]
            omega
          · exact (rlens l hr).trans hsum
        · intro ps vs hps hvs
          cases ps with
          | nil => simp at hps
          | cons p ps =>
            cases vs with
            | nil => simp at hvs
            | cons y vs =>
              have hps' : ps.length = right.length := by simpa using hps
              have hvs' : vs.length = right.length := by simpa using hvs
              obtain ⟨heL, heR⟩ := reval ps vs hps' hvs'
              rw [hsum] at heL heR
              constructor
              · intro s hs
                rw [lagrangeCombine, eval_polyAddScaled, eval_scale, eval_lagrangeTerm,
                  foldr_diff_zero (List.mem_append_left _ hs) rfl, Rat.zero_mul, Rat.mul_zero,
                  Rat.zero_add]
                exact heL s (List.mem_append_left _ hs)
              · intro q hq
                simp only [List.zip_cons_cons, List.mem_cons] at hq
                rcases hq with rfl | hq
                · rw [lagrangeCombine, eval_polyAddScaled, eval_scale, eval_lagrangeTerm,
                    ← lagrangeTerm_den, Rat.mul_inv_cancel _ hd0, Rat.mul_one,
                    heL t (List.mem_append_right _ (List.mem_cons_self ..)), Rat.add_zero]
                · have hs_in_right : q.1 ∈ right := by
                    have := List.mem_map_of_mem (f := Prod.fst) hq
                    rwa [List.map_fst_zip (by simp [hps', hvs'])] at this
                  rw [lagrangeCombine, eval_polyAddScaled, eval_scale, eval_lagrangeTerm,
                    foldr_diff_zero (List.mem_append_right _ hs_in_right) rfl,
                    Rat.zero_mul, Rat.mul_zero, Rat.zero_add]
                  exact heR q hq

private theorem lagrangeGo_of_nodup (left right : List Int) (hd : (left ++ right).Nodup) :
    ∃ basis, lagrangeGo left right = some basis := by
  induction right generalizing left with
  | nil => exact ⟨[], rfl⟩
  | cons t right ih =>
    have hperm : (left ++ t :: right).Perm (t :: (left ++ right)) := by
      exact List.perm_middle
    have hnd : (t :: (left ++ right)).Nodup := hperm.nodup_iff.mp hd
    obtain ⟨ht, _⟩ := List.nodup_cons.mp hnd
    have hd0 : (lagrangeTerm (Rat.ofInt t) (left ++ right)).2 ≠ 0 := by
      rw [lagrangeTerm_den]
      exact foldr_diff_ne_zero ht
    have hnext : ((left ++ [t]) ++ right).Nodup := by simpa [List.append_assoc] using hd
    obtain ⟨rest, hrest⟩ := ih (left ++ [t]) hnext
    let r := lagrangeTerm (Rat.ofInt t) (left ++ right)
    refine ⟨r.1.map (· * r.2⁻¹) :: rest, ?_⟩
    simp only [lagrangeGo, r, hd0, ↓reduceIte, hrest, Option.map_some]

private theorem lagrangeCombine_length (e : Nat) (basis : List (List Rat)) (ps : List Rat)
    (vs : List Int) (hbl : basis.length = ps.length) (hpl : ps.length = vs.length)
    (hlen : ∀ l ∈ basis, l.length = e) :
    (lagrangeCombine e basis ps vs).length = e := by
  induction basis generalizing ps vs with
  | nil => simp [lagrangeCombine]
  | cons l ls ih =>
    cases ps with
    | nil => simp at hbl
    | cons p ps =>
      cases vs with
      | nil => simp at hpl
      | cons y ys =>
        rw [lagrangeCombine]
        have hl : l.length = e := hlen l (List.mem_cons_self ..)
        have hrest := ih ps ys (by simpa using hbl) (by simpa using hpl)
          (fun b hb => hlen b (List.mem_cons_of_mem _ hb))
        rw [polyAddScaled_length _ _ _ (by omega), hrest]

-- Integers are compared by their decidable equality, without the order that comes with it.
attribute [-instance] Int.instLinearOrderPackage in
/-- Kronecker: precompute the Lagrange basis once per `ts` (hoisting matrix inversion out of
the divisor-tuple loop) and screen by Gauss's Lemma integrality before polynomial division. -/
def kronecker (m : List Int) (e : Nat) (ts : List Int) : Bool :=
  ts.length == e && ts.all (fun t => value (m ++ [1]) t != 0) &&
    match lagrangeBasis ts with
    | none => false
    | some basis =>
      let mRat := m.map (Hom.integers Rat).map ++ [1]
      let tPows := ts.map fun t => Rat.ofInt t ^ e
      (tuples (ts.map fun t => divisors (value (m ++ [1]) t))).all fun vs =>
        let g := lagrangeCombine e basis tPows vs
        !(g.all fun q => q.den == 1) || !decide (Divides g mRat)

inductive Evidence where
  /-- No monic factor of the degree modulo n. -/
  | modulo (n : Nat)
  /-- Kronecker's search at the given points. -/
  | values (ts : List Int)

def Evidence.refutes (m : List Int) (e : Nat) : Evidence → Bool
  | .modulo 0 => false
  | .modulo (n+1) => clear (List.finRange (n+1)) (m.map (Hom.integers (Fin (n+1))).map) e
  | .values ts => kronecker m e ts

/-- One piece of evidence for each degree from 1 to half the degree. -/
def certify (m : List Int) (ev : List Evidence) : Bool :=
  Nat.blt 0 m.length && ev.length == m.length / 2 &&
    (List.range ev.length).all fun i => (ev.getD i (.modulo 0)).refutes m (i+1)

private theorem value_append (w c : List Int) (t : Int) :
    value (w ++ c) t = value w t + t ^ w.length * value c t := by
  induction w with
  | nil => simp [value]
  | cons a w ih =>
    simp only [List.cons_append, value, List.foldr_cons] at *
    rw [ih, List.length_cons, Int.pow_succ]
    grind

def powers (x : Rat) (n : Nat) : List Rat := (List.range n).map (x ^ ·)

private theorem powers_succ (x : Rat) (n : Nat) : powers x (n+1) = 1 :: (powers x n).map (x * ·) := by
  rw [powers, List.range_succ_eq_map, List.map_cons, List.map_map, powers, List.map_map]
  congr 1
  · exact Rat.pow_zero x
  · exact List.map_congr_left fun k _ => by
      simp only [Function.comp_apply, Rat.pow_succ]; grind

private theorem dot_scale (as xs : List Rat) (c : Rat) :
    Elimination.dot (as.map (c * ·)) xs = c * Elimination.dot as xs := by
  induction as generalizing xs with
  | nil => cases xs <;> simp [Elimination.dot]
  | cons b as ih => cases xs <;> simp [Elimination.dot, ih] <;> grind

private theorem value_cast (w : List Int) (t : Int) :
    ((value w t : Int) : Rat) = Elimination.dot (powers (t : Rat) w.length) (w.map (Hom.integers Rat).map) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons, powers_succ, List.map_cons, Elimination.dot, dot_scale, ← ih]
    simp only [value, List.foldr_cons]
    change (((a + t * value w t : Int)) : Rat) = 1 * (a : Rat) + (t : Rat) * ((value w t : Int) : Rat)
    rw [Rat.intCast_add, Rat.intCast_mul]
    grind

private theorem dot_powers (x : Rat) (f : List Rat) :
    Elimination.dot (powers x f.length) f = PolynomialRoot.eval x f := by
  induction f with
  | nil => rfl
  | cons a f ih =>
    rw [List.length_cons, powers_succ, Elimination.dot, dot_scale, ih]
    exact congrArg (· + _) (Rat.one_mul a)

/-- The quotient of a + x * f by x - t: the values at t of f and of its tails. -/
def cut (t : Rat) : List Rat → List Rat
  | [] => []
  | a :: f => PolynomialRoot.eval t (a :: f) :: cut t f

private theorem cut_length (t : Rat) (f : List Rat) : (cut t f).length = f.length := by
  induction f with
  | nil => rfl
  | cons a f ih => simp [cut, ih]

private theorem eval_cut (x t a : Rat) (f : List Rat) :
    PolynomialRoot.eval x (a :: f) - PolynomialRoot.eval t (a :: f) =
      (x - t) * PolynomialRoot.eval x (cut t f) := by
  induction f generalizing a with
  | nil => simp only [PolynomialRoot.eval, cut]; grind
  | cons b f ih =>
    have := ih b
    simp only [PolynomialRoot.eval, cut] at this ⊢
    grind

private theorem cut_zero (t : Rat) (f : List Rat) (h : ∀ a ∈ cut t f, a = 0) :
    ∀ a ∈ f, a = 0 := by
  induction f with
  | nil => simp
  | cons a f ih =>
    have rest := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have first : a + t * PolynomialRoot.eval t f = 0 := h _ (List.mem_cons_self ..)
    have next : PolynomialRoot.eval t f = 0 := by
      cases f with
      | nil => rfl
      | cons b f => exact h _ (by simp [cut])
    rw [next, Rat.mul_zero, Rat.add_zero] at first
    exact List.forall_mem_cons.mpr ⟨first, rest⟩

/-- A polynomial with at least as many zeros as coefficients is zero. -/
theorem vanishing {ts : List Int} (distinct : ts.Nodup) {f : List Rat}
    (len : f.length ≤ ts.length) (h : ∀ t ∈ ts, PolynomialRoot.eval t f = 0) :
    ∀ a ∈ f, a = 0 := by
  induction ts generalizing f with
  | nil => cases f <;> simp_all
  | cons t ts ih =>
    cases f with
    | nil => simp
    | cons a f =>
      have ht := h t (List.mem_cons_self ..)
      obtain ⟨new, distinct⟩ := List.nodup_cons.mp distinct
      refine cut_zero t _ (List.forall_mem_cons.mpr ⟨ht, ih distinct ?_ fun s hs => ?_⟩)
      · simpa [cut_length] using len
      · have := eval_cut s t a f
        rw [h s (List.mem_cons_of_mem _ hs), ht] at this
        refine (zero_product (a := (s : Rat) - t) (by grind)).resolve_left fun e => new ?_
        exact Rat.intCast_inj.mp (show (s : Rat) = t by grind) ▸ hs

private theorem zip_map (ts : List Int) (f : Int → Int) (h : Int → List Int) :
    ∀ p ∈ (ts.map f).zip (ts.map h), ∃ t ∈ ts, p = (f t, h t) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    intro p hp
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨t, by simp, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := ih p hp
      exact ⟨s, by simp [hs], rfl⟩

private theorem mem_zip_map3 {ts : List Int} {f : Int → Rat} {g : Int → Int} {t : Int}
    (ht : t ∈ ts) : (t, f t, g t) ∈ ts.zip ((ts.map f).zip (ts.map g)) := by
  induction ts with
  | nil => cases ht
  | cons s ts ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons]
    rcases List.mem_cons.mp ht with rfl | ht
    · exact .inl rfl
    · exact .inr (ih ht)

attribute [-instance] Int.instLinearOrderPackage in
/-- Accepted evidence proves the polynomial irreducible over the rationals. -/
theorem certify_sound (m : List Int) (ev : List Evidence) (h : certify m ev = true) :
    Irreducible (m.map (Hom.integers Rat).map) := by
  simp only [certify, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨pos, len⟩, all⟩ := h
  refine (irreducible_iff _).mpr ⟨by simpa using pos, fun g gpos le hd => ?_⟩
  rw [List.length_map] at le
  obtain ⟨w, hw, wd⟩ := Divides.integral gpos (by omega) hd
  have wl : w.length = g.length := by rw [← hw, List.length_map]
  have refute := all (g.length - 1) (by omega)
  rw [show g.length - 1 + 1 = g.length by omega] at refute
  generalize ev.getD (g.length - 1) (.modulo 0) = x at refute
  cases x with
  | modulo n =>
    cases n with
    | zero => contradiction
    | succ n =>
      simp only [Evidence.refutes, clear] at refute
      have d := (Hom.integers (Fin (n+1))).divides wd
      rw [List.map_append, List.map_singleton, (Hom.integers (Fin (n+1))).one] at d
      have := (every_iff every_below _ _).mp refute (w.map (Hom.integers (Fin (n+1))).map)
        (by rw [List.length_map, wl])
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this d
  | values ts =>
    simp only [Evidence.refutes, kronecker, Bool.and_eq_true, beq_iff_eq] at refute
    obtain ⟨⟨tl, nz⟩, rest⟩ := refute
    rw [List.all_eq_true] at nz
    cases hb : lagrangeBasis ts with
    | none => rw [hb] at rest; cases rest
    | some basis =>
      rw [hb] at rest
      dsimp only at rest
      rw [List.all_eq_true] at rest
      obtain ⟨nd, _, blen, hlen, heval⟩ := lagrangeGo_spec [] ts hb
      simp only [List.length_nil, Nat.zero_add] at hlen heval
      obtain ⟨u, _, _, prod⟩ := wd.cofactor (by omega) (by omega)
      let vs := ts.map fun t => value (w ++ [1]) t
      have mem : vs ∈ tuples (ts.map fun t => divisors (value (m ++ [1]) t)) := by
        refine mem_tuples _ _ (by simp [vs]) fun p hp => ?_
        obtain ⟨t, ht, rfl⟩ := zip_map ts _ _ p hp
        have hnz : value (m ++ [1]) t ≠ 0 := bne_iff_ne.mp (nz t ht)
        exact mem_divisors ⟨_, (value_mul prod t).trans (Int.mul_comm _ _)⟩ hnz
      let tPows := ts.map fun t => Rat.ofInt t ^ g.length
      let interp := lagrangeCombine g.length basis tPows vs
      have ilen : interp.length = g.length :=
        lagrangeCombine_length g.length basis tPows vs (by simp [tPows, blen])
          (by simp [tPows, vs]) (fun l hl => (hlen l hl).trans tl)
      have heR := (heval tPows vs (by simp [tPows]) (by simp [vs])).2
      rw [tl] at heR
      have diff_zero : ∀ a ∈ List.zipWith (· - ·) interp g, a = 0 := by
        refine vanishing nd (by rw [List.length_zipWith, ilen, Nat.min_self]; omega) fun t ht => ?_
        have hev : ∀ (p q : List Rat), p.length = q.length →
            PolynomialRoot.eval (Rat.ofInt t) (List.zipWith (· - ·) p q) =
              PolynomialRoot.eval (Rat.ofInt t) p - PolynomialRoot.eval (Rat.ofInt t) q := by
          intro p q hpq
          induction p generalizing q with
          | nil =>
            cases q with
            | nil => simp [PolynomialRoot.eval]; grind
            | cons _ _ => simp at hpq
          | cons a p ih =>
            cases q with
            | nil => simp at hpq
            | cons b q =>
              simp only [List.zipWith_cons_cons, PolynomialRoot.eval, ih q (by simpa using hpq)]
              grind
        change PolynomialRoot.eval (Rat.ofInt t) (List.zipWith (· - ·) interp g) = 0
        rw [hev interp g ilen]
        have h1 := heR (t, Rat.ofInt t ^ g.length, value (w ++ [1]) t) (mem_zip_map3 ht)
        change PolynomialRoot.eval (Rat.ofInt t) interp =
          Rat.ofInt (value (w ++ [1]) t) - Rat.ofInt t ^ g.length at h1
        rw [h1, value_append, wl, show value [1] t = 1 by simp [value], Int.mul_one]
        have hc := value_cast w t
        rw [wl, hw, dot_powers] at hc
        have h1' : Rat.ofInt (value w t + t ^ g.length) - Rat.ofInt t ^ g.length -
            PolynomialRoot.eval (Rat.ofInt t) g = 0 := by
          have hpow : Rat.ofInt (t ^ g.length) = Rat.ofInt t ^ g.length :=
            Rat.intCast_pow t g.length
          have hadd : Rat.ofInt (value w t + t ^ g.length) =
              Rat.ofInt (value w t) + Rat.ofInt (t ^ g.length) := Rat.intCast_add _ _
          have hcast : ∀ z : Int, Rat.ofInt z = (z : Rat) := fun _ => rfl
          rw [hadd, hpow, hcast (value w t), hcast t, hc]
          grind
        exact h1'
      have eq_g : interp = g := by
        have : ∀ (p q : List Rat), p.length = q.length →
            (∀ a ∈ List.zipWith (· - ·) p q, a = 0) → p = q := by
          intro p q hpq hz
          induction p generalizing q with
          | nil => cases q <;> simp_all
          | cons a p ih =>
            cases q with
            | nil => simp at hpq
            | cons b q =>
              have hab : a - b = 0 := hz (a - b) (List.mem_cons_self ..)
              have eqab : a = b := by grind
              rw [eqab, ih q (by simpa using hpq) (fun c hc => hz c (List.mem_cons_of_mem _ hc))]
        exact this interp g ilen diff_zero
      have c := rest vs mem
      simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_false, beq_iff_eq,
        decide_eq_false_iff_not] at c
      rcases c with ⟨q, hq, hne⟩ | ndiv
      · change q ∈ interp at hq
        rw [eq_g, ← hw, List.mem_map] at hq
        obtain ⟨z, _, rfl⟩ := hq
        exact hne (by simp [Hom.integers])
      · change ¬ Divides interp _ at ndiv
        rw [eq_g] at ndiv
        exact ndiv hd

/-- An irreducible polynomial of degree two or more has no integer root. -/
theorem no_root {m : List Int} (h : Irreducible (m.map (Hom.integers Rat).map))
    (two : 2 ≤ m.length) (t : Int) : value (m ++ [1]) t ≠ 0 := fun zero => by
  have d : Divides [-t] (m ++ [1]) := (act_value ..).trans (by rw [zero]; rfl)
  have := (Hom.integers Rat).divides d
  rw [List.map_append, List.map_singleton (a := (1 : Int)), (Hom.integers Rat).one] at this
  exact ((irreducible_iff _).mp h).2 _ (by simp) (by simpa using two) this

private theorem tuples_length {ls : List (List Int)} {v : List Int} (h : v ∈ tuples ls) :
    v.length = ls.length := by
  induction ls generalizing v with
  | nil => simp_all [tuples]
  | cons xs rest ih =>
    simp only [tuples, List.mem_flatMap, List.mem_map] at h
    obtain ⟨x, _, w, hw, rfl⟩ := h
    simp [ih hw]

/-- Kronecker's test at e distinct points accepts every irreducible polynomial. -/
theorem kronecker_complete {m : List Int} (h : Irreducible (m.map (Hom.integers Rat).map))
    {e : Nat} (pos : 0 < e) (half : e ≤ m.length / 2) {ts : List Int} (distinct : ts.Nodup)
    (len : ts.length = e) : kronecker m e ts = true := by
  obtain ⟨basis, hb⟩ := lagrangeGo_of_nodup [] ts distinct
  obtain ⟨_, _, blen, hlen, _⟩ := lagrangeGo_spec [] ts hb
  simp only [List.length_nil, Nat.zero_add] at hlen
  simp only [kronecker, lagrangeBasis, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne,
    ne_eq, hb]
  refine ⟨⟨len, fun t _ => no_root h (by omega) t⟩, fun vs hv => ?_⟩
  have vl : vs.length = e := by rw [tuples_length hv, List.length_map, len]
  have gl : (lagrangeCombine e basis (ts.map fun t => Rat.ofInt t ^ e) vs).length = e :=
    lagrangeCombine_length e basis _ vs (by simp [blen]) (by simp [len, vl])
      (fun l hl => (hlen l hl).trans len)
  by_cases hd : (lagrangeCombine e basis (ts.map fun t => Rat.ofInt t ^ e) vs).all (fun q => q.den == 1) = true
  · simp only [hd, Bool.not_true, Bool.false_or]
    have ndiv : ¬ Divides (lagrangeCombine e basis (ts.map fun t => Rat.ofInt t ^ e) vs)
        (m.map (Hom.integers Rat).map ++ [1]) := fun d =>
      ((irreducible_iff _).mp h).2 _ (by omega) (by rw [gl, List.length_map]; omega) d
    simpa [Bool.not_eq_true', decide_eq_false_iff_not] using ndiv
  · simp [hd]
end
end Problema.Extension

namespace Problema.Number

open Lean.Grind

/-- A field with exact arithmetic, and the root it adjoins if it has one. -/
structure Field where
  carrier : Type
  field : Lean.Grind.Field carrier
  exact : Exact carrier
  root : Option carrier

attribute [instance] Field.field Field.exact

instance (K : Field) : DecidableEq K.carrier := K.exact.same

def rationals : Field := ⟨Rat, inferInstance, inferInstance, none⟩

/-- The residues modulo a prime. -/
def modulo (p : Nat) (h : Prime p) : Field :=
  ⟨Fin p, Residue.field h, inferInstance, none⟩

/-- Adjoin a root of a monic irreducible polynomial x^d + m[d-1] x^(d-1) + … + m[0]. -/
def adjoin (K : Field) (m : List K.carrier) (h : Extension.Irreducible m) : Field :=
  ⟨Extension m, Extension.field h, inferInstance, some (Extension.shift (Extension.constant 1))⟩

/-- Scalars built from integers and the adjoined root. -/
inductive Term where
  | int (n : Int)
  | root
  | neg (a : Term)
  | add (a b : Term)
  | sub (a b : Term)
  | mul (a b : Term)
  | div (a b : Term)
  | pow (a : Term) (n : Nat)

/-- Division by zero and a missing root are undefined. -/
def Term.eval (K : Field) : Term → Option K.carrier
  | .int n => some (Ring.intCast.intCast n)
  | .root => K.root
  | .neg a => (a.eval K).map fun x => -x
  | .add a b => (a.eval K).bind fun x => (b.eval K).map fun y => x + y
  | .sub a b => (a.eval K).bind fun x => (b.eval K).map fun y => x - y
  | .mul a b => (a.eval K).bind fun x => (b.eval K).map fun y => x * y
  | .div a b => (a.eval K).bind fun x => (b.eval K).bind fun y => if y = 0 then none else some (x / y)
  | .pow a n => (a.eval K).map fun x => x ^ n

/-- Counts as themselves, field elements by one coordinate. -/
def view (K : Field) (part : Nat) : Option (Elimination.Value K.carrier) → Option Rat
  | some (.number n) => some n
  | some (.element a) => (Exact.parts a)[part]?
  | none => none

end Problema.Number
