import Problema.Extension

namespace Problema

open Lean.Grind

/-- Decidable equality, and finitely many rational coordinates that display
    an element and determine it. -/
class Exact (R : Type) where
  same : DecidableEq R
  size : Nat
  parts : R → List Rat
  sized : ∀ a, (parts a).length = size
  faithful : ∀ a b, parts a = parts b → a = b

instance : Exact Rat where
  same := inferInstance
  size := 1
  parts a := [a]
  sized _ := rfl
  faithful _ _ h := (List.cons.inj h).1

instance : Exact Int where
  same := inferInstance
  size := 1
  parts a := [(a : Rat)]
  sized _ := rfl
  faithful _ _ h := Rat.intCast_inj.mp (List.cons.inj h).1

instance (n : Nat) : Exact (Fin n) where
  same := inferInstance
  size := 1
  parts a := [((a.val : Int) : Rat)]
  sized _ := rfl
  faithful _ _ h := Fin.ext (Int.ofNat.inj (Rat.intCast_inj.mp (List.cons.inj h).1))

instance {R : Type} [Exact R] (m : List R) : Exact (Extension m) where
  same u v := letI := Exact.same (R := R); decidable_of_iff (u.val = v.val) Subtype.ext_iff.symm
  size := m.length * Exact.size R
  parts v := v.val.flatMap Exact.parts
  sized v := by
    have (xs : List R) : (xs.flatMap Exact.parts).length = xs.length * Exact.size R := by
      induction xs with
      | nil => simp
      | cons a xs ih => rw [List.flatMap_cons, List.length_append, ih, Exact.sized,
          List.length_cons, Nat.succ_mul, Nat.add_comm]
    rw [this, v.property]
  faithful u v h := by
    have (xs ys : List R) (len : xs.length = ys.length)
        (h : xs.flatMap Exact.parts = ys.flatMap Exact.parts) : xs = ys := by
      induction xs generalizing ys with
      | nil => cases ys <;> first | rfl | contradiction
      | cons a xs ih =>
        cases ys with
        | nil => contradiction
        | cons b ys =>
          rw [List.flatMap_cons, List.flatMap_cons] at h
          have ⟨l, r⟩ := List.append_inj h ((Exact.sized a).trans (Exact.sized b).symm)
          rw [Exact.faithful a b l, ih ys (by simpa using len) r]
    exact Subtype.ext (this _ _ (u.property.trans v.property.symm) h)

/-- Turn an inverse into the field structure that Lean's algebra expects. -/
@[implicit_reducible] def fieldOf {F : Type} [ring : CommRing F] (inv : F → F) (distinct : (0 : F) ≠ 1)
    (zero : inv 0 = 0) (cancel : ∀ a, a ≠ 0 → a * inv a = 1) : Field F :=
  have unique (a b : F) (h : a * b = 1) : b = inv a := by
    have ne : a ≠ 0 := fun e => distinct (by rw [← h, e]; grind)
    have := cancel a ne
    grind
  have double (a : F) : inv (inv a) = a := by
    by_cases h : a = 0
    · rw [h, zero, zero]
    · exact (unique _ _ (by rw [CommSemiring.mul_comm]; exact cancel a h)).symm
  { ring with
    inv := inv
    div a b := a * inv b
    zpow := ⟨fun a n => match n with
      | .ofNat n => a ^ n
      | .negSucc n => inv (a ^ (n+1))⟩
    div_eq_mul_inv := fun _ _ => rfl
    zero_ne_one := distinct
    inv_zero := zero
    mul_inv_cancel := cancel _
    zpow_zero := fun a => Semiring.pow_zero a
    zpow_succ := fun a n => Semiring.pow_succ a n
    zpow_neg := fun a n => by
      match n with
      | .ofNat 0 =>
        change a ^ (0 : Nat) = inv (a ^ (0 : Nat))
        rw [Semiring.pow_zero]
        exact unique 1 1 (by grind)
      | .ofNat (n+1) => rfl
      | .negSucc n => exact (double _).symm }

/-- A number above one whose only divisors are one and itself. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

namespace Prime

/-- 6k ± 1 wheel trial division starting at d = 5 (3× fewer iterations than stepping by 1). -/
def scan (p : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | k+1, d =>
    bif Nat.blt p (d*d) then true
    else bif Nat.beq (p % d) 0 then false
    else bif Nat.beq (p % (d + 2)) 0 then false
    else scan p k (d + 6)

def test (p : Nat) : Bool :=
  bif Nat.blt p 2 then false
  else bif Nat.beq p 2 then true
  else bif Nat.beq p 3 then true
  else bif Nat.beq (p % 2) 0 then false
  else bif Nat.beq (p % 3) 0 then false
  else scan p p 5

private theorem scan_sound (p k d : Nat) (hd : d % 6 = 5) (h : scan p k d = true) (e : Nat)
    (de : d ≤ e) (ep : e*e ≤ p) (e2 : e % 2 ≠ 0) (e3 : e % 3 ≠ 0) : ¬ e ∣ p := by
  induction k generalizing d with
  | zero => contradiction
  | succ k ih =>
    simp only [scan, Bool.cond_eq_ite, Nat.blt_eq, Nat.beq_eq] at h
    split at h
    · rename_i lt
      have := Nat.mul_le_mul de de
      omega
    · split at h
      · contradiction
      · rename_i nd0
        split at h
        · contradiction
        · rename_i nd2
          by_cases eq0 : d = e
          · subst eq0; exact fun dv => nd0 (Nat.mod_eq_zero_of_dvd dv)
          · by_cases eq2 : d + 2 = e
            · subst eq2; exact fun dv => nd2 (Nat.mod_eq_zero_of_dvd dv)
            · have next : d + 6 ≤ e := by omega
              exact ih (d + 6) (by omega) h next

theorem of_test {p : Nat} (h : test p = true) : Prime p := by
  simp only [test, Bool.cond_eq_ite, Nat.blt_eq, Nat.beq_eq] at h
  split at h
  · contradiction
  split at h
  · subst p
    refine ⟨by omega, fun d hd => ?_⟩
    have := Nat.le_of_dvd (by omega) hd
    have := Nat.pos_of_dvd_of_pos hd (by omega)
    omega
  split at h
  · subst p
    refine ⟨by omega, fun d hd => ?_⟩
    have := Nat.le_of_dvd (by omega) hd
    have := Nat.pos_of_dvd_of_pos hd (by omega)
    by_cases h2 : d = 2
    · subst h2; exact absurd (Nat.mod_eq_zero_of_dvd hd) (by decide)
    · omega
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i ge2 ne2 ne3 np2 np3
  refine ⟨by omega, fun d hd => ?_⟩
  obtain ⟨e, he⟩ := hd
  have no := scan_sound p p 5 (by decide) h
  by_cases d1 : d = 1
  · exact .inl d1
  by_cases e1 : e = 1
  · exact .inr (by rw [he, e1, Nat.mul_one])
  have d0 : d ≠ 0 := by intro z; rw [z, Nat.zero_mul] at he; omega
  have e0 : e ≠ 0 := by intro z; rw [z, Nat.mul_zero] at he; omega
  have not_dvd2 : ∀ x, x ∣ p → x % 2 ≠ 0 := fun x hx h2 =>
    np2 (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h2) hx))
  have not_dvd3 : ∀ x, x ∣ p → x % 3 ≠ 0 := fun x hx h3 =>
    np3 (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h3) hx))
  by_cases le : d ≤ e
  · have hd2 := not_dvd2 d ⟨e, he⟩
    have hd3 := not_dvd3 d ⟨e, he⟩
    exact absurd ⟨e, he⟩ (no d (by omega) (by rw [he]; exact Nat.mul_le_mul_left d le) hd2 hd3)
  · have he2 := not_dvd2 e ⟨d, by rw [he, Nat.mul_comm]⟩
    have he3 := not_dvd3 e ⟨d, by rw [he, Nat.mul_comm]⟩
    exact absurd ⟨d, by rw [he, Nat.mul_comm]⟩
      (no e (by omega) (by rw [he]; exact Nat.mul_le_mul_right e (by omega)) he2 he3)

/-- Every number above one has a prime divisor. -/
theorem exists_dvd (n : Nat) (h : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : Prime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · have ⟨d, hd, ne⟩ : ∃ d, d ∣ n ∧ ¬ (d = 1 ∨ d = n) := by
        apply Classical.byContradiction
        intro no
        exact hp ⟨h, fun d hd => Classical.byContradiction fun ne => no ⟨d, hd, ne⟩⟩
      have pos := Nat.pos_of_dvd_of_pos hd (by omega)
      have le := Nat.le_of_dvd (by omega) hd
      have ⟨p, pp, pd⟩ := ih d (by omega) (by omega)
      exact ⟨p, pp, Nat.dvd_trans pd hd⟩

end Prime

namespace Residue

/-- Extended Euclid: a*x + b*y is the greatest common divisor. -/
def bezout : Nat → Nat → Nat → Int × Int
  | 0, _, _ => (1, 0)
  | k+1, a, b =>
    match b with
    | 0 => (1, 0)
    | b+1 =>
      let r := bezout k (b+1) (a % (b+1))
      (r.2, r.1 - (a / (b+1) : Nat) * r.2)

theorem bezout_exact (k a b : Nat) (h : b ≤ k) :
    (a : Int) * (bezout k a b).1 + b * (bezout k a b).2 = Nat.gcd a b := by
  induction k generalizing a b with
  | zero =>
    have : b = 0 := by omega
    subst this
    simp [bezout]
  | succ k ih =>
    cases b with
    | zero => simp [bezout]
    | succ b =>
      have lt := Nat.mod_lt a (Nat.succ_pos b)
      have e := ih (b+1) (a % (b+1)) (by have : a % (b+1) < b+1 := lt; omega)
      rw [Nat.gcd_comm (b+1), ← Nat.gcd_rec, Nat.gcd_comm] at e
      have split : (a : Int) = (b+1 : Nat) * (a / (b+1) : Nat) + (a % (b+1) : Nat) := by
        exact_mod_cast (Nat.div_add_mod a (b+1)).symm
      rw [bezout]
      dsimp only
      grind

def inverse {p : Nat} (h : 0 < p) (a : Fin p) : Fin p :=
  ⟨((bezout p a.val p).1 % p).toNat, (Int.toNat_lt (Int.emod_nonneg _ (by omega))).mpr
    (Int.emod_lt_of_pos _ (by omega))⟩

theorem inverse_correct {p : Nat} (hp : Prime p) (a : Fin p) (ne : a.val ≠ 0) :
    (a.val * (inverse (Nat.lt_trans Nat.zero_lt_one hp.1) a).val) % p = 1 := by
  have co : Nat.gcd a.val p = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_right a.val p) with h | h
    · exact h
    · have := Nat.le_of_dvd (by omega) (h ▸ Nat.gcd_dvd_left a.val p)
      omega
  have e := bezout_exact p a.val p (Nat.le_refl p)
  rw [co] at e
  have pos : (p : Int) ≠ 0 := by have := hp.1; omega
  apply Int.ofNat.inj
  change ((a.val * ((bezout p a.val p).1 % p).toNat % p : Nat) : Int) = 1
  rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ pos),
    Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have : (a.val : Int) * (bezout p a.val p).1 = 1 + (p : Int) * (-(bezout p a.val p).2) := by
    rw [Int.mul_neg]; omega
  rw [this, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by decide) (by have := hp.1; omega)

@[implicit_reducible] def field {p : Nat} (hp : Prime p) : Field (Fin p) :=
  have := hp.1
  letI : NeZero p := ⟨by omega⟩
  fieldOf (inverse (by omega)) (by
      intro h
      have := congrArg Fin.val h
      change 0 % p = 1 % p at this
      rw [Nat.zero_mod, Nat.mod_eq_of_lt hp.1] at this
      contradiction) (by
      apply Fin.ext
      have : bezout p 0 p = (0, 1) := by
        obtain ⟨k, rfl⟩ : ∃ k, p = k+1 := ⟨p-1, by omega⟩
        cases k <;> simp [bezout]
      simp [inverse, this]) (by
      intro a ne
      apply Fin.ext
      have h := inverse_correct hp a (fun e => ne (Fin.ext e))
      exact (Fin.val_mul ..).trans (h.trans (Nat.mod_eq_of_lt hp.1).symm))

end Residue
end Problema
