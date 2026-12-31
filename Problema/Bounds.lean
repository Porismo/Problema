import Problema.Interval
import Problema.Depends
import Problema.PolynomialRoot
/-!
What a condition on numbers says about the names in it, before they have values. A `Number` is an
expression: an interval for its value, what follows for the names if the value is in an interval,
and a polynomial. A `Claim` is what follows from a condition. All of this can only be too wide,
never too narrow: a row for which a condition is true stays in the box when the condition is used.
-/

namespace Problema.General.Bounds

/-! ### Polynomials -/

/-- A polynomial in some names, with intervals as coefficients: the powers of the first name, and
for each of them a polynomial in the other names. -/
def Form : List Nat → Type
  | [] => Interval
  | _ :: ns => List (Form ns)

namespace Form

noncomputable def constant (I : Interval) (ns : List Nat) : Form ns :=
  ns.rec (motive := Form) I fun _ _ c => [c]

/-- The name `n`. Its interval is `I`, if it is not one of the names of the polynomial. -/
noncomputable def name (n : Nat) (I : Interval) (ns : List Nat) : Form ns :=
  ns.rec (motive := Form) I fun m ns c =>
    if% Nat.beq m n then [constant (.point .zero) ns, constant (.point .one) ns] else [c]

noncomputable def neg (ns : List Nat) : Form ns → Form ns :=
  ns.rec (motive := fun ns => Form ns → Form ns) Interval.neg fun _ _ f p => p.map f

/-- Add two lists from the first element on. -/
noncomputable def zip {α : Type} (f : α → α → α) (p : List α) : List α → List α :=
  p.rec (fun q => q) fun a p rest q => q.rec (a :: p) fun b q _ => f a b :: rest q

noncomputable def add (ns : List Nat) : Form ns → Form ns → Form ns :=
  ns.rec (motive := fun ns => Form ns → Form ns → Form ns) Interval.add fun _ _ f p q => zip f p q

noncomputable def mul (ns : List Nat) : Form ns → Form ns → Form ns :=
  ns.rec (motive := fun ns => Form ns → Form ns → Form ns) Interval.mul fun _ ns f p q =>
    p.rec [] fun c _ rest => zip (add ns) (q.map (f c)) (constant (.point .zero) ns :: rest)

noncomputable def pow (ns : List Nat) (p : Form ns) (n : Nat) : Form ns :=
  n.rec (constant (.point .one) ns) fun _ q => mul ns p q

noncomputable def scale (I : Interval) (ns : List Nat) : Form ns → Form ns :=
  ns.rec (motive := fun ns => Form ns → Form ns) I.mul fun _ _ f p => p.map f

/-- `c₀ - c₁ x + c₂ x² - …`: what the polynomial is for `-x`. -/
noncomputable def turn {α : Type} (neg : α → α) (p : List α) : List α :=
  p.rec [] fun c _ rest => c :: rest.map neg

/-- The values of `c₀ + c₁ x + c₂ x² + …` for `x` in `J`. -/
noncomputable def horner (J : Interval) (p : List Interval) : Interval :=
  p.rec (.point .zero) fun c _ rest => c.add (J.mul rest)

/-- A polynomial in the other names that is not above `c₀ + c₁ x + c₂ x² + …` for `x ≥ 0` in `J`.
The part that is multiplied by `x` counts at the lower end of `J` if it is never negative. -/
noncomputable def along (J : Interval) (ns : List Nat) (least : Form ns → End)
    (p : List (Form ns)) : Option (Form ns) :=
  p.rec (some (constant (.point .zero) ns)) fun c rest R => rest.rec (some c) fun _ _ _ =>
    R.rec none fun R => (least R).rec none fun l =>
      if% l.nonneg then J.low.rec none fun a => some (add ns c (scale (.point a) ns R))
      else J.high.rec none fun b => some (add ns c (constant (.point (b.mul l).neg) ns))

/-- `c - d² / (4 u)`, which is not above `c + d x + e x²` for `e ≥ u > 0`. -/
noncomputable def square (ns : List Nat) (least : Form ns → End) (c d e : Form ns) :
    Option (Form ns) :=
  (least e).rec none fun u =>
    if% u.positive then
      some (add ns c (scale (.point ((u.mul (.int 4)).inverse.neg)) ns (mul ns d d)))
    else none

/-- Force `a` once before checking positivity so call-by-name kernels never duplicate `least`. -/
private noncomputable def keepPositive (a : End) (b : Unit → End) : End :=
  a.rec (b ()) fun u => u.force fun u => if% u.positive then some u else End.both (some u) (b ())

/-- An end of the values of a polynomial for the numbers in a box. -/
noncomputable def least (X : Box) (ns : List Nat) : Form ns → End :=
  ns.rec (motive := fun ns => Form ns → End) Interval.low fun n ns least p =>
    let J := X.find n
    let ends : End :=
      if% J.low.nonneg then (along J ns least p).rec none least
      else if% J.high.nonneg then (along J.neg ns least (turn (neg ns) p)).rec none least
      else (horner J (p.map fun c => ⟨least c, least (neg ns c), false⟩)).low
    match p with
    | [c, d, e] =>
      keepPositive ends fun _ => (square ns least c d e).rec none least
    | _ => ends

/-- The numbers, if each interval has only one. -/
noncomputable def exact (p : List Interval) : Option (List Rat) :=
  p.rec (some []) fun I _ rest => I.pointed.rec none fun a => a.force fun a =>
    rest.rec none fun cs => some (a.value :: cs)

/-- The rational roots of a polynomial in one name, if its coefficients are exact and not all 0. The
first and the last one must not be large: their divisors are found by trying all smaller numbers up
to the square root. -/
noncomputable def roots (p : List Interval) : Option (List Rat) :=
  (exact p).rec none fun cs =>
    let zs := PolynomialRoot.clearDen cs
    if% PolynomialRoot.allZero cs then none else
    if% Nat.ble (PolynomialRoot.low zs + PolynomialRoot.low zs.reverse) 2147483648 then
      some (PolynomialRoot.compute .rational cs)
    else none

end Form

/-! ### Conditions -/

/-- What follows from a condition. `use` makes a box smaller; there is none if the condition is
impossible in the box. `clash` is a stronger test for that. `roots` has all numbers that a name can
be if the condition is true, if it finds them. -/
structure Claim where
  use : Box → Option Box
  clash : Box → Bool := fun _ => false
  roots : Box → Nat → Option (List Rat) := fun _ _ => none

/-! ### Numbers -/

/-- What is known about an expression that is a number: an interval for the numbers in a box, what
follows for the box if the number is in an interval, and the expression as a polynomial. There is
none of them if the expression has no value in the box. -/
structure Number where
  image : Box → Option Interval
  narrow : Interval → Box → Option Box
  form : (ns : List Nat) → Box → Option (Form ns)

namespace Number

/-- A polynomial that is only an interval. -/
noncomputable def flat (image : Box → Option Interval) (ns : List Nat) (X : Box) :
    Option (Form ns) := (image X).rec none fun I => some (.constant I ns)

noncomputable def constant (a : Num) : Number where
  image _ := some (.point a)
  narrow T X := if% T.allows a then some X else none
  form ns _ := some (.constant (.point a) ns)

noncomputable def name (n : Nat) : Number where
  image X := some (X.find n)
  narrow T X := X.cut n T
  form ns X := some (.name n (X.find n) ns)

noncomputable def neg (A : Number) : Number where
  image X := (A.image X).rec none fun I => some I.neg
  narrow T X := A.narrow T.neg X
  form ns X := (A.form ns X).rec none fun p => some (p.neg ns)

noncomputable def add (A B : Number) : Number where
  image X := (A.image X).rec none fun I => (B.image X).rec none fun J => some (I.add J)
  narrow T X := (A.image X).rec none fun I => (B.image X).rec none fun J =>
    (A.narrow (T.add J.neg) X).rec none fun X => B.narrow (T.add I.neg) X
  form ns X := (A.form ns X).rec none fun p => (B.form ns X).rec none fun q => some (p.add ns q)

noncomputable def mul (A B : Number) : Number where
  image X := (A.image X).rec none fun I => (B.image X).rec none fun J => some (I.mul J)
  narrow T X := (A.image X).rec none fun I => (B.image X).rec none fun J =>
    (T.quotient J).rec none fun K => (A.narrow K X).rec none fun X =>
      (T.quotient I).rec none fun K => B.narrow K X
  form ns X := (A.form ns X).rec none fun p => (B.form ns X).rec none fun q => some (p.mul ns q)

noncomputable def div (A B : Number) : Number where
  image X := (A.image X).rec none fun I => (B.image X).rec none fun J => J.inverse.rec none fun K =>
    some (I.mul K)
  narrow T X := (A.image X).rec none fun I => (B.image X).rec none fun J =>
    (A.narrow (T.mul J) X).rec none fun X => (I.quotient T).rec none fun K => B.narrow K X
  form ns X := (A.form ns X).rec none fun p => (B.image X).rec none fun J =>
    J.inverse.rec none fun K => some (p.mul ns (.constant K ns))

/-- `|a| ^ n`, if `even` is true, or `a ^ n` for an odd number `n`. -/
noncomputable def raise (even : Bool) (n : Nat) (A : Number) : Number where
  image X := (A.image X).rec none fun I => some (I.power even n)
  narrow T X := (A.image X).rec none fun I =>
    if% even then (roots n I.whole T).rec none fun R =>
      if% I.low.nonneg then A.narrow R X else if% I.high.nonneg then A.narrow R.neg X
      else A.narrow ⟨R.high, R.high, false⟩ X
    else if% (if% I.low.nonneg then true else T.low.nonneg) then
      (roots n I.whole T).rec none fun R => A.narrow R X
    else if% (if% I.high.nonneg then true else T.high.nonneg) then
      (roots n I.whole T.neg).rec none fun R => A.narrow R.neg X
    else some X
  form ns X := if% (if% Nat.blt (if% even then 1 else 0) n then Nat.ble n 8 else false) then
      (A.form ns X).rec none fun p => some (p.pow ns n)
    else (A.image X).rec none fun I => some (.constant (I.power even n) ns)

noncomputable def floor (A : Number) : Number :=
  let image (X : Box) : Option Interval := (A.image X).rec none fun I =>
    some ⟨I.low.map fun a => a.neg.ceil.neg, I.high.map Num.ceil, true⟩
  { image
    narrow := fun T X => A.narrow ⟨T.low, T.high.add (some (.int (-1))), false⟩ X
    form := flat image }

/-- The remainder `r` of `a` and `b`. If `a - r` is not 0, `b` is at most as large, because it
divides this number. -/
noncomputable def mod (A B : Number) : Number :=
  let image (X : Box) : Option Interval := (B.image X).rec none fun J =>
    some ⟨some .zero, (J.low.either J.high).add (some .one), true⟩
  { image
    narrow := fun T X => (A.image X).rec none fun I =>
      (I.add T.neg).force fun D =>
        if% D.apart then
          let size := D.low.either D.high
          B.narrow ⟨size, size, false⟩ X
        else some X
    form := flat image }

noncomputable def max (A B : Number) : Number :=
  let image (X : Box) : Option Interval :=
    (A.image X).rec none fun I => (B.image X).rec none fun J =>
    some ⟨I.low.both J.low, I.high.either J.high, if% I.whole then J.whole else false⟩
  { image
    narrow := fun T X => Box.hull
      ((A.narrow T X).rec none fun X => B.narrow ⟨none, T.high, false⟩ X)
      ((B.narrow T X).rec none fun X => A.narrow ⟨none, T.high, false⟩ X)
    form := flat image }

noncomputable def min (A B : Number) : Number := (max A.neg B.neg).neg

/-- The number under a condition. -/
noncomputable def given (c : Claim) (A : Number) : Number where
  image X := (c.use X).rec none A.image
  narrow T X := (c.use X).rec none fun X => A.narrow T X
  form ns X := (c.use X).rec none fun X => A.form ns X

/-- One of two numbers. -/
noncomputable def union (A B : Number) : Number :=
  let image (X : Box) : Option Interval :=
    (A.image X).rec (B.image X) fun I => (B.image X).rec (some I) fun J => some (I.join J)
  { image
    narrow := fun T X => Box.hull (A.narrow T X) (B.narrow T X)
    form := flat image }

/-- `a - b` as a polynomial in these names. -/
noncomputable def difference (A B : Number) (ns : List Nat) (X : Box) : Option (Form ns) :=
  (A.form ns X).rec none fun p => (B.form ns X).rec none fun q => some (p.add ns (q.neg ns))

/-- `a - b` is above 0, or at least 0 if `strict` is true. -/
noncomputable def above (strict : Bool) (A B : Number) (X : Box) : Bool :=
  (difference A B (X.map Prod.fst) X).rec true fun D =>
    if% strict then (D.least X _).nonneg else (D.least X _).positive

end Number

namespace Claim

/-- Nothing follows. -/
def any : Claim := { use := some }

/-- This is impossible. -/
def never : Claim := ⟨fun _ => none, fun _ => true, fun _ _ => some []⟩

noncomputable def and (a b : Claim) : Claim where
  use X := (a.use X).rec none b.use
  clash X := if% a.clash X then true else b.clash X
  roots X n := (a.roots X n).rec (b.roots X n) some

noncomputable def or (a b : Claim) : Claim where
  use X := Box.hull (a.use X) (b.use X)
  clash X := if% a.clash X then b.clash X else false
  roots X n := (a.roots X n).rec none fun u => (b.roots X n).rec none fun w => some (u ++ w)

/-- `a`, if the box passes a test. -/
noncomputable def provided (test : Box → Bool) (a : Claim) : Claim where
  use X := if% test X then a.use X else some X
  clash X := if% test X then a.clash X else false
  roots X n := if% test X then a.roots X n else none

/-- `a ≤ b`, or `a < b` if `strict` is true. -/
noncomputable def less (strict : Bool) (A B : Number) : Claim where
  use X := (A.image X).rec none fun I => (B.image X).rec none fun J =>
    let below (l h : End) : Option Box :=
      (A.narrow ⟨none, h, false⟩ X).rec none fun X => B.narrow ⟨l, none, false⟩ X
    if% strict then
      if% (if% I.whole then J.whole else false) then
        below (I.low.add (some .one)) (J.high.add (some .one))
      else if% (I.low.add J.high).nonneg then none else below I.low J.high
    else below I.low J.high
  clash := Number.above strict A B

noncomputable def same (A B : Number) : Claim where
  use X := (A.image X).rec none fun I => (B.image X).rec none fun J =>
    (A.narrow J X).rec none fun X => B.narrow I X
  clash X := if% Number.above false A B X then true else Number.above false B A X
  roots X n := (A.difference B [n] X).rec none Form.roots

/-- The number `a` in `I` differs from the only number in `J`. -/
noncomputable def beside (A : Number) (I J : Interval) (X : Box) : Option Box :=
  J.pointed.rec (some X) fun c =>
    if% (if% I.whole then c.whole else false) then
      A.narrow ⟨if% I.low.is c then some (c.add .one) else none,
        if% I.high.is c.neg then some (c.neg.add .one) else none, false⟩ X
    else I.pointed.rec (some X) fun a =>
      if% (if% a.le c then c.le a else false) then none else some X

noncomputable def differ (A B : Number) : Claim where
  use X := (A.image X).rec none fun I => (B.image X).rec none fun J =>
    (beside A I J X).rec none fun X => beside B J I X

noncomputable def zero (A : Number) : Claim := same A (.constant .zero)

end Claim

/-! ## All of this is right -/

/-! ### The values of polynomials -/

/-- `q` is `a₀ + a₁ x + a₂ x² + …` for numbers `aᵢ` that the coefficients have. -/
def Series {α : Type} (has : α → Rat → Prop) (x : Rat) : List α → Rat → Prop
  | [], q => q = 0
  | c :: p, q => ∃ a b, has c a ∧ Series has x p b ∧ q = a + x * b

namespace Series
variable {α β : Type} {has : α → Rat → Prop} {x a b : Rat}

theorem map {has' : β → Rat → Prop} {f : α → β} (g : Rat → Rat) (zero : g 0 = 0)
    (linear : ∀ a b, g (a + x * b) = g a + x * g b) (h : ∀ c a, has c a → has' (f c) (g a)) :
    {p : List α} → {q : Rat} → Series has x p q → Series has' x (p.map f) (g q)
  | [], _, rfl => zero
  | _ :: _, _, ⟨a, b, ha, hb, rfl⟩ =>
    ⟨g a, g b, h _ a ha, map g zero linear h hb, linear a b⟩

theorem zip {f : α → α → α} (h : ∀ c d a b, has c a → has d b → has (f c d) (a + b)) :
    {p q : List α} → {a b : Rat} → Series has x p a → Series has x q b →
      Series has x (Form.zip f p q) (a + b)
  | [], _, _, b, rfl, k => by rw [Rat.zero_add]; exact k
  | _ :: _, [], a, _, k, rfl => by rw [Rat.add_zero]; exact k
  | _ :: _, _ :: _, _, _, ⟨a, b, ha, hb, rfl⟩, ⟨c, d, hc, hd, rfl⟩ =>
    ⟨a + c, b + d, h _ _ _ _ ha hc, zip h hb hd, by grind⟩

/-- The polynomial for `-x`. -/
theorem turn {neg : α → α} (h : ∀ c a, has c a → has (neg c) (-a)) :
    {p : List α} → {q : Rat} → Series has x p q → Series has (-x) (Form.turn neg p) q
  | [], _, k => k
  | _ :: _, _, ⟨a, b, ha, hb, rfl⟩ =>
    ⟨a, -b, ha, map Neg.neg Rat.neg_zero (fun a b => by grind) h (turn h hb), by grind⟩

theorem horner {J : Interval} (h : J.Has x) :
    {p : List Interval} → {q : Rat} → Series Interval.Has x p q → (Form.horner J p).Has q
  | [], _, rfl => .point .zero
  | _ :: _, _, ⟨_, _, ha, hb, rfl⟩ => ha.add (h.mul (horner h hb))

end Series

namespace Form

/-- The polynomial has the value `q` for the numbers in `y`. -/
def Has (y : Env) : (ns : List Nat) → Form ns → Rat → Prop
  | [], I, q => Interval.Has I q
  | n :: ns, p, q => Series (Has y ns) (number y n) p q

variable {y : Env} {p q : Rat}

theorem constant_has {I : Interval} (h : I.Has q) : (ns : List Nat) → Has y ns (constant I ns) q
  | [] => h
  | _ :: ns => ⟨q, 0, constant_has h ns, rfl, by rw [Rat.mul_zero, Rat.add_zero]⟩

theorem name_has {n : Nat} {I : Interval} (h : I.Has (number y n)) :
    (ns : List Nat) → Has y ns (name n I ns) (number y n)
  | [] => h
  | m :: ns => by
    show Series _ _ (if% Nat.beq m n then [constant (.point .zero) ns, constant (.point .one) ns]
      else [name n I ns]) _
    cases e : Nat.beq m n
    · exact ⟨_, 0, name_has h ns, rfl, by rw [Rat.mul_zero, Rat.add_zero]⟩
    · cases Nat.eq_of_beq_eq_true e
      exact ⟨0, 1, constant_has (.point .zero) ns, ⟨1, 0, constant_has (.point .one) ns, rfl,
        by rw [Rat.mul_zero, Rat.add_zero]⟩, by rw [Rat.mul_one, Rat.zero_add]⟩

theorem neg_has : (ns : List Nat) → {f : Form ns} → {q : Rat} → Has y ns f q →
    Has y ns (f.neg ns) (-q)
  | [], _, _, h => Interval.Has.neg h
  | n :: ns, _, _, h => Series.map (has := Has y ns) (x := number y n) Neg.neg Rat.neg_zero
    (fun a b => by grind) (fun _ _ => neg_has ns) h

theorem scale_has {I : Interval} (k : I.Has p) :
    (ns : List Nat) → {f : Form ns} → {q : Rat} → Has y ns f q → Has y ns (f.scale I ns) (p * q)
  | [], _, _, h => Interval.Has.mul k h
  | n :: ns, _, _, h => Series.map (has := Has y ns) (x := number y n) (p * ·) (Rat.mul_zero p)
    (fun a b => by grind) (fun _ _ => scale_has k ns) h

theorem add_has : (ns : List Nat) → {f g : Form ns} → {p q : Rat} → Has y ns f p → Has y ns g q →
    Has y ns (f.add ns g) (p + q)
  | [], _, _, _, _, h, k => Interval.Has.add h k
  | _ :: ns, _, _, _, _, h, k => Series.zip (fun _ _ _ _ => add_has ns) h k

/-- One name more in a product. -/
theorem mul_cons {n : Nat} {ns : List Nat} (one : ∀ {f g : Form ns} {p q : Rat}, Has y ns f p →
    Has y ns g q → Has y ns (f.mul ns g) (p * q)) {g : Form (n :: ns)} (k : Has y (n :: ns) g q) :
    (f : List (Form ns)) → {p : Rat} → Series (Has y ns) (number y n) f p →
      Series (Has y ns) (number y n) (Form.mul (n :: ns) f g) (p * q)
  | [], _, rfl => Rat.zero_mul q
  | _ :: f, _, ⟨a, b, ha, hb, rfl⟩ => by
    have h1 := Series.map (has := Has y ns) (x := number y n) (a * ·) (Rat.mul_zero a)
      (fun a b => by grind) (fun _ _ => one ha) k
    have h2 : Series (Has y ns) (number y n) (constant (.point .zero) ns :: Form.mul (n :: ns) f g)
        (number y n * (b * q)) :=
      ⟨0, b * q, constant_has (.point .zero) ns, mul_cons one k f hb, (Rat.zero_add _).symm⟩
    have := Series.zip (fun _ _ _ _ => add_has ns) h1 h2
    rwa [← Rat.mul_assoc, ← Rat.add_mul] at this

theorem mul_has : (ns : List Nat) → {f g : Form ns} → {p q : Rat} → Has y ns f p → Has y ns g q →
    Has y ns (f.mul ns g) (p * q)
  | [], _, _, _, _, h, k => Interval.Has.mul h k
  | _ :: ns, f, _, _, _, h, k => mul_cons (mul_has ns) k f h

theorem pow_has (ns : List Nat) {f : Form ns} (h : Has y ns f q) :
    (n : Nat) → Has y ns (f.pow ns n) (q ^ n)
  | 0 => Rat.pow_zero q ▸ constant_has (.point .one) ns
  | n + 1 => by
    rw [Rat.pow_succ, Rat.mul_comm]
    exact mul_has ns h (pow_has ns h n)

/-- The other names of a polynomial have a lower end. -/
def Lower (y : Env) (ns : List Nat) (least : Form ns → End) : Prop :=
  ∀ f q, Has y ns f q → (least f).Below q

theorem along_le {ns : List Nat} {J : Interval} {x : Rat} (hx : 0 ≤ x) (hJ : J.Has x)
    {least : Form ns → End} (low : Lower y ns least) : (p : List (Form ns)) → {q : Rat} →
    Series (Has y ns) x p q → {R : Form ns} → along J ns least p = some R →
    ∃ r, Has y ns R r ∧ r ≤ q
  | [], _, rfl, _, rfl => ⟨0, constant_has (.point .zero) ns, Rat.le_refl⟩
  | [_], _, ⟨a, _, ha, rfl, rfl⟩, _, rfl =>
    ⟨a, ha, same_le (by rw [Rat.mul_zero, Rat.add_zero])⟩
  | c :: d :: p, _, ⟨a, b, ha, hb, rfl⟩, R, e => by
    change (along J ns least (d :: p)).rec none (fun R => (least R).rec none fun l =>
      if% l.nonneg then J.low.rec none fun a => some (add ns c (scale (.point a) ns R))
      else J.high.rec none fun b => some (add ns c (constant (.point (b.mul l).neg) ns))) = some R at e
    cases k : along J ns least (d :: p) with
    | none => rw [k] at e; nomatch e
    | some S =>
      rw [k] at e
      obtain ⟨s, hs, le⟩ := along_le hx hJ low (d :: p) hb k
      have low := low S s hs
      obtain ⟨l, h, _⟩ := J
      dsimp only at e
      cases hm : least S with
      | none => rw [hm] at e; nomatch e
      | some m =>
        rw [hm] at e low
        dsimp only at e
        cases e1 : m.nonneg <;> rw [e1] at e
        · cases h with
          | none => nomatch e
          | some h =>
            cases e
            refine ⟨_, add_has ns ha (constant_has (.point _) ns), Rat.add_le_add_left.mpr ?_⟩
            rw [Num.neg_value, Num.mul_value]
            exact Interval.product_high hJ.high.get hx (Rat.le_of_lt (Num.not_nonneg e1))
              (Rat.le_trans low.get le)
        · cases l with
          | none => nomatch e
          | some l =>
            cases e
            refine ⟨_, add_has ns ha (scale_has (.point l) ns hs), Rat.add_le_add_left.mpr ?_⟩
            exact Interval.product_low hJ.low.get hx (low.nonneg e1) le

theorem square_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (Rat.neg_le_neg h) (Rat.neg_le_neg h)
    rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at this

/-- `(2 u x + d)²` is not negative. -/
theorem square_low {c d e u x : Rat} (hu : 0 < u) (h : u ≤ e) :
    c + -(u * 4)⁻¹ * (d * d) ≤ c + x * (d + x * (e + x * 0)) := by
  have hu := Rat.mul_pos hu (by decide : (0 : Rat) < 4)
  have one := Rat.inv_mul_cancel _ (Rat.ne_of_gt hu)
  have pos := Rat.le_of_lt (Rat.inv_pos.mpr hu)
  generalize (u * 4)⁻¹ = t at one pos
  have h1 := Rat.mul_nonneg pos (square_nonneg (2 * u * x + d))
  have h2 := Rat.mul_le_mul_of_nonneg_left h (square_nonneg x)
  have : t * ((2 * u * x + d) * (2 * u * x + d)) = x * d + x * x * u + t * (d * d) := by grind
  grind

theorem square_le {ns : List Nat} {x : Rat} {least : Form ns → End} (low : Lower y ns least)
    {c d e : Form ns} {q : Rat} (h : Series (Has y ns) x [c, d, e] q) {R : Form ns}
    (k : square ns least c d e = some R) : ∃ r, Has y ns R r ∧ r ≤ q := by
  obtain ⟨a, _, ha, ⟨b, _, hb, ⟨e', _, he, rfl, rfl⟩, rfl⟩, rfl⟩ := h
  have low := low e e' he
  unfold square at k
  cases m : least e with
  | none => rw [m] at k; nomatch k
  | some u =>
    rw [m] at k low
    dsimp only at k
    cases pos : u.positive <;> rw [pos] at k <;> cases k
    have hu := (Num.positive_iff u).mp pos
    refine ⟨_, add_has ns ha (scale_has (.point _) ns (mul_has ns hb hb)), ?_⟩
    have ne : (u.mul (.int 4)).value ≠ 0 := by
      rw [Num.mul_value]; exact Rat.ne_of_gt (Rat.mul_pos hu (by decide))
    rw [Num.neg_value, Num.inverse_value _ ne, Num.mul_value]
    exact square_low hu low.get

theorem either_low {a : End} {b : Unit → End} (h : a.Below q) (k : (b ()).Below q) :
    End.Below (keepPositive a b) q := by
  cases a with
  | none => exact k
  | some u =>
    dsimp only [keepPositive]
    rw [Num.force_eq]
    cases u.positive
    · exact h.both k
    · exact h

theorem least_below {X : Box} (hX : X.Holds y) : (ns : List Nat) → Lower y ns (least X ns)
  | [], _, _, h => Interval.Has.low h
  | n :: ns, p, q, h => by
    have low := least_below hX ns
    have hJ := hX.find n
    change Series (Has y ns) (number y n) p q at h
    have best {R : Option (Form ns)} (ok : ∀ S, R = some S → ∃ r, Has y ns S r ∧ r ≤ q) :
        End.Below (R.rec none (least X ns)) q := by
      cases R with
      | none => exact .none
      | some R =>
        obtain ⟨r, hr, le⟩ := ok R rfl
        exact (low R r hr).trans le
    have ends : End.Below (if% (X.find n).low.nonneg
        then (along (X.find n) ns (least X ns) p).rec none (least X ns)
        else if% (X.find n).high.nonneg
        then (along (X.find n).neg ns (least X ns) (turn (neg ns) p)).rec none (least X ns)
        else (horner (X.find n) (p.map fun c => ⟨least X ns c, least X ns (neg ns c), false⟩)).low)
        q := by
      cases e1 : (X.find n).low.nonneg
      · cases e2 : (X.find n).high.nonneg
        · have := Series.map (has' := Interval.Has) (f := fun c =>
            (⟨least X ns c, least X ns (neg ns c), false⟩ : Interval)) id rfl (fun _ _ => rfl)
            (fun c a h => ⟨low c a h, low _ _ (neg_has ns h), nofun⟩) h
          exact (Series.horner hJ this).low
        · exact best fun S e => along_le (hJ.high.nonneg e2) hJ.neg low _
            (Series.turn (fun _ _ => neg_has ns) h) e
      · exact best fun S e => along_le (hJ.low.nonneg e1) hJ low _ h e
    rcases p with _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, p⟩⟩⟩⟩
    · exact ends
    · exact ends
    · exact ends
    · exact either_low (b := fun _ => _) ends (best fun S k => square_le low h k)
    · exact ends

theorem exact_has {x : Rat} : {p : List Interval} → {q : Rat} → {cs : List Rat} →
    Series Interval.Has x p q → exact p = some cs → q = PolynomialRoot.eval x cs
  | [], _, _, h, e => by cases e; exact h
  | I :: p, _, cs, ⟨a, b, ha, hb, rfl⟩, e => by
    change I.pointed.rec none (fun a => a.force fun a =>
      (exact p).rec none fun cs => some (a.value :: cs)) = some cs at e
    cases e1 : I.pointed with
    | none => rw [e1] at e; nomatch e
    | some c =>
      rw [e1] at e
      dsimp only at e
      rw [Num.force_eq] at e
      cases e2 : exact p with
      | none => rw [e2] at e; nomatch e
      | some cs =>
        rw [e2] at e
        cases e
        rw [PolynomialRoot.eval, ← exact_has hb e2, ← ha.pointed e1]

theorem roots_has {n : Nat} {p : Form [n]} {qs : List Rat} (h : Has y [n] p 0)
    (e : roots p = some qs) : number y n ∈ qs := by
  unfold roots at e
  cases e1 : exact p with
  | none => rw [e1] at e; nomatch e
  | some cs =>
    rw [e1] at e
    dsimp only at e
    generalize Nat.ble _ 2147483648 = small at e
    cases e2 : PolynomialRoot.allZero cs <;> rw [e2] at e <;> cases small <;> cases e
    rw [← PolynomialRoot.computed]
    exact (PolynomialRoot.roots_iff _ cs _).mpr ⟨e2, rfl, (exact_has h e1).symm⟩

end Form

/-! ### What holds for a row -/

/-- The claim is right for the row: it keeps every box in which the row is, and the value of a name
is one of its roots. -/
def Claim.Holds (c : Claim) (y : Env) : Prop :=
  ∀ X : Box, X.Holds y → (∃ Z, c.use X = some Z ∧ Z.Holds y) ∧ c.clash X = false ∧
    ∀ n qs, c.roots X n = some qs → number y n ∈ qs

/-- What is known about a number is right for `q`. -/
structure Number.Holds (N : Number) (y : Env) (q : Rat) : Prop where
  image : ∀ X, Box.Holds X y → ∃ I, N.image X = some I ∧ I.Has q
  narrow : ∀ T X, T.Has q → Box.Holds X y → ∃ Z, N.narrow T X = some Z ∧ Z.Holds y
  form : ∀ ns X, Box.Holds X y → ∃ p, N.form ns X = some p ∧ Form.Has y ns p q

namespace Number
variable {A B : Number} {y : Env} {a b q : Rat}

theorem flat_has {image : Box → Option Interval}
    (h : ∀ X, Box.Holds X y → ∃ I, image X = some I ∧ I.Has q) (ns : List Nat) (X : Box)
    (hX : X.Holds y) : ∃ p, flat image ns X = some p ∧ Form.Has y ns p q := by
  obtain ⟨I, e, hI⟩ := h X hX
  unfold flat
  rw [e]
  exact ⟨_, rfl, Form.constant_has hI ns⟩

theorem constant_holds (c : Num) : (constant c).Holds y c.value where
  image _ _ := ⟨_, rfl, .point c⟩
  narrow T X hT hX := by
    dsimp only [constant]
    rw [hT.allows]
    exact ⟨X, rfl, hX⟩
  form ns _ _ := ⟨_, rfl, Form.constant_has (.point c) ns⟩

theorem name_holds (n : Nat) : (name n).Holds y (number y n) where
  image _ hX := ⟨_, rfl, hX.find n⟩
  narrow _ _ hT hX := hX.cut hT
  form ns _ hX := ⟨_, rfl, Form.name_has (hX.find n) ns⟩

theorem Holds.neg (h : A.Holds y a) : A.neg.Holds y (-a) where
  image X hX := by
    obtain ⟨I, e, hI⟩ := h.image X hX
    dsimp only [Number.neg]
    rw [e]
    exact ⟨_, rfl, hI.neg⟩
  narrow T X hT hX := h.narrow T.neg X (Rat.neg_neg a ▸ hT.neg) hX
  form ns X hX := by
    obtain ⟨p, e, hp⟩ := h.form ns X hX
    dsimp only [Number.neg]
    rw [e]
    exact ⟨_, rfl, Form.neg_has ns hp⟩

theorem add_holds (h : A.Holds y a) (k : B.Holds y b) : (A.add B).Holds y (a + b) where
  image X hX := by
    obtain ⟨I, e, hI⟩ := h.image X hX
    obtain ⟨J, e', hJ⟩ := k.image X hX
    dsimp only [add]
    rw [e, e']
    exact ⟨_, rfl, hI.add hJ⟩
  narrow T X hT hX := by
    obtain ⟨I, e, hI⟩ := h.image X hX
    obtain ⟨J, e', hJ⟩ := k.image X hX
    have h1 := hT.add hJ.neg
    have h2 := hT.add hI.neg
    rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h1
    rw [Rat.add_comm a, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h2
    obtain ⟨Y, e2, hY⟩ := h.narrow _ X h1 hX
    dsimp only [add]
    rw [e, e']
    dsimp only
    rw [e2]
    exact k.narrow _ Y h2 hY
  form ns X hX := by
    obtain ⟨p, e, hp⟩ := h.form ns X hX
    obtain ⟨p', e', hp'⟩ := k.form ns X hX
    dsimp only [add]
    rw [e, e']
    exact ⟨_, rfl, Form.add_has ns hp hp'⟩

theorem mul_holds (h : A.Holds y a) (k : B.Holds y b) : (A.mul B).Holds y (a * b) where
  image X hX := by
    obtain ⟨I, e, hI⟩ := h.image X hX
    obtain ⟨J, e', hJ⟩ := k.image X hX
    dsimp only [mul]
    rw [e, e']
    exact ⟨_, rfl, hI.mul hJ⟩
  narrow T X hT hX := by
    obtain ⟨I, e, hI⟩ := h.image X hX
    obtain ⟨J, e', hJ⟩ := k.image X hX
    obtain ⟨K, e1, hK⟩ := hT.quotient hJ
    obtain ⟨L, e2, hL⟩ := (Rat.mul_comm a b ▸ hT).quotient hI
    obtain ⟨Y, e3, hY⟩ := h.narrow K X hK hX
    dsimp only [mul]
    rw [e, e']
    dsimp only
    rw [e1]
    dsimp only
    rw [e3]
    dsimp only
    rw [e2]
    exact k.narrow L Y hL hY
  form ns X hX := by
    obtain ⟨p, e, hp⟩ := h.form ns X hX
    obtain ⟨p', e', hp'⟩ := k.form ns X hX
    dsimp only [mul]
    rw [e, e']
    exact ⟨_, rfl, Form.mul_has ns hp hp'⟩

theorem div_holds (h : A.Holds y a) (k : B.Holds y b) (hb : b ≠ 0) :
    (A.div B).Holds y (a / b) where
  image X hX := by
    obtain ⟨I, e, hI⟩ := h.image X hX
    obtain ⟨J, e', hJ⟩ := k.image X hX
    obtain ⟨K, e2, hK⟩ := hJ.inverse hb
    dsimp only [div]
    rw [e, e']
    dsimp only
    rw [e2]
    exact ⟨_, rfl, Rat.div_def a b ▸ hI.mul hK⟩
  narrow T X hT hX := by
    obtain ⟨I, e, hI⟩ := h.image X hX
    obtain ⟨J, e', hJ⟩ := k.image X hX
    have back := Rat.div_mul_cancel (a := a) hb
    obtain ⟨Y, e2, hY⟩ := h.narrow _ X (back ▸ hT.mul hJ) hX
    obtain ⟨K, e3, hK⟩ := (Rat.mul_comm (a / b) b ▸ back.symm ▸ hI).quotient hT
    dsimp only [div]
    rw [e, e']
    dsimp only
    rw [e2]
    dsimp only
    rw [e3]
    exact k.narrow K Y hK hY
  form ns X hX := by
    obtain ⟨p, e, hp⟩ := h.form ns X hX
    obtain ⟨J, e', hJ⟩ := k.image X hX
    obtain ⟨K, e2, hK⟩ := hJ.inverse hb
    dsimp only [div]
    rw [e, e']
    dsimp only
    rw [e2]
    exact ⟨_, rfl, Rat.div_def a b ▸ Form.mul_has ns hp (Form.constant_has hK ns)⟩

theorem neg_abs_le (a : Rat) : -a.abs ≤ a ∧ -a.abs ≤ -a := by
  rcases Rat.le_total (a := 0) (b := a) with k | k
  · rw [Rat.abs_of_nonneg k]
    exact ⟨Rat.le_trans (Rat.neg_le_neg k) k, Rat.le_refl⟩
  · rw [Rat.abs_of_nonpos k, Rat.neg_neg]
    exact ⟨Rat.le_refl, Rat.le_trans k (Rat.neg_le_neg k)⟩

theorem abs_pow_form {n : Nat} (e : n = 1 ∨ n % 2 = 0) (m : 1 < n) : a.abs ^ n = a ^ n :=
  abs_pow_even a (e.resolve_left (Nat.ne_of_gt m))

theorem raise_form {even : Bool} {n : Nat} {r : Rat} (h : A.Holds y a)
    (flat : ∀ I : Interval, I.Has a → (I.power even n).Has r)
    (same : (if% even then 1 else 0) < n → r = a ^ n)
    (ns : List Nat) (X : Box) (hX : X.Holds y) :
    ∃ p, (raise even n A).form ns X = some p ∧ Form.Has y ns p r := by
  obtain ⟨p, e, hp⟩ := h.form ns X hX
  obtain ⟨I, e', hI⟩ := h.image X hX
  dsimp only [raise]
  cases k : (if% Nat.blt (if% even then 1 else 0) n then Nat.ble n 8 else false)
  · dsimp only
    rw [e']
    exact ⟨_, rfl, Form.constant_has (flat I hI) ns⟩
  · dsimp only
    rw [e, same (Nat.le_of_ble_eq_true (if_and k).1)]
    exact ⟨_, rfl, Form.pow_has ns hp n⟩

theorem raise_even {n : Nat} (hn : n ≠ 0) (e : n = 1 ∨ n % 2 = 0) (h : A.Holds y a) :
    (A.raise true n).Holds y (a.abs ^ n) where
  image X hX := by
    obtain ⟨I, e, hI⟩ := h.image X hX
    dsimp only [raise]
    rw [e]
    exact ⟨_, rfl, hI.power_even n⟩
  narrow T X hT hX := by
    obtain ⟨I, e, hI⟩ := h.image X hX
    obtain ⟨R, e', hR⟩ := roots_has hn Rat.abs_nonneg (fun w => (hI.whole w).abs) hT
    dsimp only [raise]
    rw [e]
    dsimp only
    rw [e']
    dsimp only
    cases e1 : I.low.nonneg
    · cases e2 : I.high.nonneg
      · have ⟨h1, h2⟩ := neg_abs_le a
        exact h.narrow _ X ⟨hR.high.trans h1, hR.high.trans h2, nofun⟩ hX
      · have := hI.high.nonneg e2
        rw [Rat.abs_of_nonpos (Rat.neg_le_neg_iff.mp this)] at hR
        exact h.narrow _ X (Rat.neg_neg a ▸ hR.neg) hX
    · rw [Rat.abs_of_nonneg (hI.low.nonneg e1)] at hR
      exact h.narrow _ X hR hX
  form := raise_form h (fun _ k => k.power_even n) (abs_pow_form e)

theorem or_split {a b : Bool} (h : (if% a then true else b) = true) : a = true ∨ b = true := by
  cases a
  · exact .inr h
  · exact .inl rfl

theorem nonneg_of_pow {n : Nat} (hn : n % 2 = 1) (h : 0 ≤ a ^ n) : 0 ≤ a := by
  refine Rat.not_lt.mp fun k => Rat.not_lt.mpr h ?_
  have := Rat.pow_pos (n := n) (Rat.neg_lt_neg k)
  rw [neg_pow_odd a hn] at this
  exact Rat.neg_lt_neg_iff.mp this

theorem raise_odd {n : Nat} (hn : n % 2 = 1) (h : A.Holds y a) :
    (A.raise false n).Holds y (a ^ n) where
  image X hX := by
    obtain ⟨I, e, hI⟩ := h.image X hX
    dsimp only [raise]
    rw [e]
    exact ⟨_, rfl, hI.power_odd hn⟩
  narrow T X hT hX := by
    obtain ⟨I, e, hI⟩ := h.image X hX
    have ne : n ≠ 0 := fun z => by rw [z] at hn; nomatch hn
    dsimp only [raise]
    rw [e]
    dsimp only
    cases e1 : (if% I.low.nonneg then true else T.low.nonneg)
    · cases e2 : (if% I.high.nonneg then true else T.high.nonneg)
      · exact ⟨X, rfl, hX⟩
      · have neg : 0 ≤ -a := (or_split e2).elim (fun k => hI.high.nonneg k) fun k =>
          nonneg_of_pow hn (neg_pow_odd a hn ▸ hT.high.nonneg k)
        obtain ⟨R, e3, hR⟩ := roots_has ne neg (fun w => (hI.whole w).neg)
          (neg_pow_odd a hn ▸ hT.neg)
        dsimp only
        rw [e3]
        exact h.narrow _ X (Rat.neg_neg a ▸ hR.neg) hX
    · have pos : 0 ≤ a := (or_split e1).elim (fun k => hI.low.nonneg k) fun k =>
        nonneg_of_pow hn (hT.low.nonneg k)
      obtain ⟨R, e3, hR⟩ := roots_has ne pos hI.whole hT
      dsimp only
      rw [e3]
      exact h.narrow _ X hR hX
  form := raise_form h (fun _ k => k.power_odd hn) fun _ => rfl

/-- The end of `a`, rounded down, is an end of `⌊a⌋`. -/
theorem floor_low {x : Num} (h : x.value ≤ a) : x.neg.ceil.neg.value ≤ (a.floor : Rat) := by
  have := x.neg.le_ceil
  generalize e : x.neg.ceil.top = c
  have top := x.neg.ceil_top
  rw [e] at top
  rw [top, Num.neg_value] at this
  rw [top, Num.neg_value]
  have h : -(Num.int c).value ≤ a := Rat.le_trans (Rat.neg_le_iff.mp this) h
  have e : -(Num.int c).value = ((-c : Int) : Rat) := (Rat.intCast_neg c).symm
  rw [e] at h ⊢
  exact Rat.intCast_le_intCast.mpr (Rat.le_floor_iff.mpr h)

theorem floor_high {x : Num} (h : x.value ≤ -a) : x.ceil.value ≤ -(a.floor : Rat) := by
  rw [← Rat.intCast_neg, Num.ceil_value, Rat.intCast_neg]
  exact Rat.le_trans h (Rat.neg_le_neg (Rat.floor_le a))

theorem floor_holds (h : A.Holds y a) : A.floor.Holds y (a.floor : Rat) := by
  have image (X : Box) (hX : X.Holds y) :
      ∃ I, A.floor.image X = some I ∧ I.Has (a.floor : Rat) := by
    obtain ⟨I, e, hI⟩ := h.image X hX
    dsimp only [floor]
    rw [e]
    exact ⟨_, rfl, hI.low.map _ fun _ => floor_low, hI.high.map _ fun _ => floor_high,
      fun _ => ⟨_, rfl⟩⟩
  refine ⟨image, fun T X hT hX => h.narrow _ X ⟨?_, ?_, nofun⟩ hX, flat_has image⟩
  · exact hT.low.trans (Rat.floor_le a)
  · have := Rat.neg_le_neg (Rat.le_of_lt (Rat.lt_floor_add_one a))
    rw [Rat.intCast_add, Rat.neg_add] at this
    exact (hT.high.add (End.below_some Rat.le_refl)).trans this

theorem intCast_abs (i : Int) : (i : Rat).abs = ((i.natAbs : Int) : Rat) := by
  rcases Int.le_total 0 i with h | h
  · rw [Rat.abs_of_nonneg (Rat.intCast_nonneg.mpr h), Int.natAbs_of_nonneg h]
  · rw [Rat.abs_of_nonpos (Rat.intCast_nonpos.mpr h), Int.ofNat_natAbs_of_nonpos h, Rat.intCast_neg]

theorem either_abs {c d : End} (h : c.Below a) (k : d.Below (-a)) :
    (c.either d).Below (-a.abs) := by
  rcases Rat.le_total (a := 0) (b := a) with p | p
  · rw [Rat.abs_of_nonneg p]
    exact k.either_right c
  · rw [Rat.abs_of_nonpos p, Rat.neg_neg]
    exact h.either_left d

/-- The remainder of `i` and `j`, in the way in which it is defined. -/
theorem mod_holds {i j : Int} (hj : j ≠ 0) (h : A.Holds y (i : Rat)) (k : B.Holds y (j : Rat)) :
    (A.mod B).Holds y ((i % j : Int) : Rat) := by
  have low : (0 : Rat) ≤ ((i % j : Int) : Rat) := Rat.intCast_le_intCast.mpr (Int.emod_nonneg i hj)
  have high : -(j : Rat).abs + 1 ≤ -((i % j : Int) : Rat) := by
    have : -(j.natAbs : Int) + 1 ≤ -(i % j) := by have := Int.emod_lt i hj; omega
    have := Rat.intCast_le_intCast.mpr this
    rwa [Rat.intCast_add, Rat.intCast_neg, Rat.intCast_neg, ← intCast_abs] at this
  have image (X : Box) (hX : X.Holds y) :
      ∃ I, (A.mod B).image X = some I ∧ I.Has ((i % j : Int) : Rat) := by
    obtain ⟨J, e, hJ⟩ := k.image X hX
    dsimp only [mod]
    rw [e]
    exact ⟨_, rfl, End.below_some low,
      ((either_abs hJ.low hJ.high).add (End.below_some Rat.le_refl)).trans high, fun _ => ⟨_, rfl⟩⟩
  refine ⟨image, fun T X hT hX => ?_, flat_has image⟩
  obtain ⟨I, e, hI⟩ := h.image X hX
  dsimp only [mod]
  rw [e]
  dsimp only
  rw [Interval.force_eq]
  have hD := hI.add hT.neg
  cases e1 : (I.add T.neg).apart
  · exact ⟨X, rfl, hX⟩
  · have ne := hD.apart e1
    have e : (i : Rat) + -((i % j : Int) : Rat) = ((i - i % j : Int) : Rat) := by
      rw [Rat.intCast_sub, Rat.sub_eq_add_neg]
    rw [e] at ne hD
    have dvd : j ∣ i - i % j := Int.dvd_self_sub_emod
    have le := Nat.le_of_dvd (Nat.pos_of_ne_zero fun z => ne (by rw [Int.natAbs_eq_zero.mp z]; rfl))
      (Int.natAbs_dvd_natAbs.mpr dvd)
    have le : (j : Rat).abs ≤ ((i - i % j : Int) : Rat).abs := by
      rw [intCast_abs, intCast_abs]
      exact Rat.intCast_le_intCast.mpr (Int.ofNat_le.mpr le)
    have size := (either_abs hD.low hD.high).trans (Rat.neg_le_neg le)
    have ⟨h1, h2⟩ := neg_abs_le (j : Rat)
    exact k.narrow _ X ⟨size.trans h1, size.trans h2, nofun⟩ hX

theorem max_left (hb : b ≤ a) (h : A.Holds y a) (k : B.Holds y b) : (A.max B).Holds y a := by
  have image (X : Box) (hX : X.Holds y) : ∃ I, (A.max B).image X = some I ∧ I.Has a := by
    obtain ⟨I, e, hI⟩ := h.image X hX
    obtain ⟨J, e', hJ⟩ := k.image X hX
    dsimp only [max]
    rw [e, e']
    exact ⟨_, rfl, hI.low.both (hJ.low.trans hb), hI.high.either_left _,
      fun w => hI.whole (if_and w).1⟩
  refine ⟨image, fun T X hT hX => Box.hull_holds (.inl ?_), flat_has image⟩
  obtain ⟨Z, e, hZ⟩ := h.narrow T X hT hX
  rw [e]
  exact k.narrow _ Z ⟨.none, hT.high.trans (Rat.neg_le_neg hb), nofun⟩ hZ

theorem max_right (hb : a ≤ b) (h : A.Holds y a) (k : B.Holds y b) : (A.max B).Holds y b := by
  have image (X : Box) (hX : X.Holds y) : ∃ I, (A.max B).image X = some I ∧ I.Has b := by
    obtain ⟨I, e, hI⟩ := h.image X hX
    obtain ⟨J, e', hJ⟩ := k.image X hX
    dsimp only [max]
    rw [e, e']
    exact ⟨_, rfl, (hI.low.trans hb).both hJ.low, hJ.high.either_right _,
      fun w => hJ.whole (if_and w).2⟩
  refine ⟨image, fun T X hT hX => Box.hull_holds (.inr ?_), flat_has image⟩
  obtain ⟨Z, e, hZ⟩ := k.narrow T X hT hX
  rw [e]
  exact h.narrow _ Z ⟨.none, hT.high.trans (Rat.neg_le_neg hb), nofun⟩ hZ

theorem max_holds (h : A.Holds y a) (k : B.Holds y b) : (A.max B).Holds y (Max.max a b) := by
  rw [Rat.max_def]
  split
  · exact max_right ‹_› h k
  · exact max_left (Rat.le_of_lt (Rat.not_le.mp ‹_›)) h k

theorem min_holds (h : A.Holds y a) (k : B.Holds y b) : (A.min B).Holds y (Min.min a b) := by
  rw [Rat.min_def]
  split
  · exact Rat.neg_neg a ▸ (max_left (Rat.neg_le_neg ‹_›) h.neg k.neg).neg
  · exact Rat.neg_neg b ▸
      (max_right (Rat.neg_le_neg (Rat.le_of_lt (Rat.not_le.mp ‹_›))) h.neg k.neg).neg

/-- What is known about a number under a condition that is true. -/
theorem given_holds {c : Claim} (hc : c.Holds y) (h : A.Holds y a) : (given c A).Holds y a where
  image X hX := by
    obtain ⟨Z, e, hZ⟩ := (hc X hX).1
    dsimp only [given]
    rw [e]
    exact h.image Z hZ
  narrow T X hT hX := by
    obtain ⟨Z, e, hZ⟩ := (hc X hX).1
    dsimp only [given]
    rw [e]
    exact h.narrow T Z hT hZ
  form ns X hX := by
    obtain ⟨Z, e, hZ⟩ := (hc X hX).1
    dsimp only [given]
    rw [e]
    exact h.form ns Z hZ

theorem union_holds (h : A.Holds y a ∨ B.Holds y a) : (A.union B).Holds y a := by
  have image (X : Box) (hX : X.Holds y) : ∃ I, (A.union B).image X = some I ∧ I.Has a := by
    dsimp only [union]
    rcases h with h | h
    · obtain ⟨I, e, hI⟩ := h.image X hX
      rw [e]
      cases B.image X with
      | none => exact ⟨_, rfl, hI⟩
      | some J => exact ⟨_, rfl, hI.join_left J⟩
    · obtain ⟨J, e, hJ⟩ := h.image X hX
      rw [e]
      cases A.image X with
      | none => exact ⟨_, rfl, hJ⟩
      | some I => exact ⟨_, rfl, hJ.join_right I⟩
  exact ⟨image, fun T X hT hX => Box.hull_holds (h.imp (fun h => h.narrow T X hT hX)
    fun h => h.narrow T X hT hX), flat_has image⟩

theorem difference_holds (h : A.Holds y a) (k : B.Holds y b) (ns : List Nat) (X : Box)
    (hX : X.Holds y) : ∃ p, difference A B ns X = some p ∧ Form.Has y ns p (a + -b) := by
  obtain ⟨p, e, hp⟩ := h.form ns X hX
  obtain ⟨q, e', hq⟩ := k.form ns X hX
  dsimp only [difference]
  rw [e, e']
  exact ⟨_, rfl, Form.add_has _ hp (Form.neg_has _ hq)⟩

/-- If two numbers are equal, a name has one of the roots of their difference. -/
theorem roots_hold (h : A.Holds y a) (k : B.Holds y a) (X : Box) (hX : X.Holds y) (n : Nat)
    (qs : List Rat) (e : (difference A B [n] X).rec none Form.roots = some qs) :
    number y n ∈ qs := by
  obtain ⟨p, e', hp⟩ := difference_holds h k [n] X hX
  rw [e'] at e
  exact Form.roots_has (Rat.add_neg_cancel a ▸ hp) e

/-- `a - b` is not found to be above 0 in a row where `a` is at most `b`. -/
theorem above_false {strict : Bool} (h : A.Holds y a) (k : B.Holds y b) (le : a ≤ b)
    (lt : strict = true → a < b) (X : Box) (hX : X.Holds y) : above strict A B X = false := by
  obtain ⟨p, e, hp⟩ := difference_holds h k (X.map Prod.fst) X hX
  have low := Form.least_below hX _ _ _ hp
  dsimp only [above]
  rw [e]
  cases strict <;> refine Bool.eq_false_iff.mpr fun z => ?_
  · exact Rat.not_lt.mpr le (by have := low.positive z; grind)
  · exact Rat.not_le.mpr (lt rfl) (by have := low.nonneg z; grind)

end Number

/-! ### Claims -/

namespace Claim
variable {A B : Number} {c d : Claim} {X : Box} {y : Env} {a b : Rat}

theorem any_holds : any.Holds y := fun X hX => ⟨⟨X, rfl, hX⟩, rfl, nofun⟩

theorem Holds.and (h : c.Holds y) (k : d.Holds y) : (c.and d).Holds y := fun X hX => by
  obtain ⟨⟨Z, e, hZ⟩, h2, h3⟩ := h X hX
  dsimp only [Claim.and]
  rw [e, h2]
  refine ⟨(k Z hZ).1, (k X hX).2.1, fun n => ?_⟩
  cases e : c.roots X n with
  | none => exact (k X hX).2.2 n
  | some u => exact fun _ e' => Option.some.inj e' ▸ h3 n u e

theorem or_roots (h : (∀ n qs, c.roots X n = some qs → number y n ∈ qs) ∨
    ∀ n qs, d.roots X n = some qs → number y n ∈ qs) (n : Nat) (qs : List Rat)
    (e : (c.or d).roots X n = some qs) : number y n ∈ qs := by
  dsimp only [Claim.or] at e
  cases e1 : c.roots X n with
  | none => rw [e1] at e; nomatch e
  | some u =>
    cases e2 : d.roots X n with
    | none => rw [e1, e2] at e; nomatch e
    | some w =>
      rw [e1, e2] at e
      cases e
      exact List.mem_append.mpr (h.imp (fun h => h n u e1) fun h => h n w e2)

theorem Holds.or_left (h : c.Holds y) (d : Claim) : (c.or d).Holds y := fun X hX => by
  refine ⟨Box.hull_holds (.inl (h X hX).1), ?_, or_roots (.inl (h X hX).2.2)⟩
  dsimp only [Claim.or]
  rw [(h X hX).2.1]

theorem Holds.or_right (h : d.Holds y) (c : Claim) : (c.or d).Holds y := fun X hX => by
  refine ⟨Box.hull_holds (.inr (h X hX).1), ?_, or_roots (.inr (h X hX).2.2)⟩
  dsimp only [Claim.or]
  rw [(h X hX).2.1]
  cases c.clash X <;> rfl

theorem Holds.provided {test : Box → Bool} (h : ∀ X, X.Holds y → test X = true → c.Holds y) :
    (provided test c).Holds y := fun X hX => by
  dsimp only [Claim.provided]
  cases e : test X
  · exact ⟨⟨X, rfl, hX⟩, rfl, nofun⟩
  · exact h X hX e X hX

theorem less_holds {strict : Bool} (h : A.Holds y a) (k : B.Holds y b) (le : a ≤ b)
    (lt : strict = true → a < b) : (less strict A B).Holds y := fun X hX => by
  refine ⟨?_, Number.above_false h k le lt X hX, nofun⟩
  obtain ⟨I, e, hI⟩ := h.image X hX
  obtain ⟨J, e', hJ⟩ := k.image X hX
  have below {l m : End} (hl : l.Below b) (hm : m.Below (-a)) :
      ∃ Z, (A.narrow ⟨none, m, false⟩ X).rec none (fun X => B.narrow ⟨l, none, false⟩ X) = some Z ∧
        Z.Holds y := by
    obtain ⟨Z, e, hZ⟩ := h.narrow ⟨none, m, false⟩ X ⟨.none, hm, nofun⟩ hX
    rw [e]
    exact k.narrow _ Z ⟨hl, .none, nofun⟩ hZ
  have plain := below (hI.low.trans le) (hJ.high.trans (Rat.neg_le_neg le))
  dsimp only [Claim.less]
  rw [e, e']
  cases strict
  · exact plain
  · have lt := lt rfl
    dsimp only
    cases e1 : (if% I.whole then J.whole else false)
    · have : (I.low.add J.high).nonneg = false := Bool.eq_false_iff.mpr fun z =>
        Rat.not_le.mpr lt (by have := (hI.low.add hJ.high).nonneg z; grind)
      dsimp only
      rw [this]
      exact plain
    · obtain ⟨i, rfl⟩ := hI.whole (if_and e1).1
      obtain ⟨j, rfl⟩ := hJ.whole (if_and e1).2
      have lt : i + 1 ≤ j := Rat.intCast_lt_intCast.mp lt
      have lt := Rat.intCast_le_intCast.mpr lt
      rw [Rat.intCast_add] at lt
      have one : End.Below (some .one) ((1 : Int) : Rat) := End.below_some Rat.le_refl
      exact below ((hI.low.add one).trans lt) ((hJ.high.add one).trans (by grind))

theorem same_holds (h : A.Holds y a) (k : B.Holds y a) : (same A B).Holds y := fun X hX => by
  obtain ⟨I, e, hI⟩ := h.image X hX
  obtain ⟨J, e', hJ⟩ := k.image X hX
  dsimp only [Claim.same]
  rw [e, e', Number.above_false (strict := false) h k Rat.le_refl nofun X hX,
    Number.above_false (strict := false) k h Rat.le_refl nofun X hX]
  obtain ⟨Z, e, hZ⟩ := h.narrow J X hJ hX
  dsimp only
  rw [e]
  exact ⟨k.narrow I Z hI hZ, rfl, Number.roots_hold h k X hX⟩

theorem beside_holds (h : A.Holds y a) {I J : Interval} (hI : I.Has a) (hJ : J.Has b) (ne : a ≠ b)
    (X : Box) (hX : X.Holds y) : ∃ Z, beside A I J X = some Z ∧ Z.Holds y := by
  unfold beside
  cases e : J.pointed with
  | none => exact ⟨X, rfl, hX⟩
  | some c =>
    have hb := hJ.pointed e
    subst hb
    dsimp only
    cases e1 : (if% I.whole then c.whole else false)
    · cases e2 : I.pointed with
      | none => exact ⟨X, rfl, hX⟩
      | some x =>
        dsimp only
        cases e3 : (if% x.le c then c.le x else false)
        · exact ⟨X, rfl, hX⟩
        · obtain ⟨h1, h2⟩ := if_and e3
          exact absurd (hI.pointed e2 ▸ Rat.le_antisymm ((Num.le_iff _ _).mp h1)
            ((Num.le_iff _ _).mp h2)) ne
    · obtain ⟨i, rfl⟩ := hI.whole (if_and e1).1
      obtain ⟨j, hj⟩ := Num.whole_value (if_and e1).2
      have one : Num.one.value = ((1 : Int) : Rat) := rfl
      refine h.narrow _ X ⟨?_, ?_, nofun⟩ hX
      · cases e3 : I.low.is c
        · exact .none
        · have le := hI.low.is e3
          refine End.below_some ?_
          rw [Num.add_value, one]
          rw [hj] at le ne ⊢
          have le : j ≤ i := Rat.intCast_le_intCast.mp le
          have ne : i ≠ j := fun z => ne (congrArg _ z)
          rw [← Rat.intCast_add]
          exact Rat.intCast_le_intCast.mpr (by omega)
      · cases e3 : I.high.is c.neg
        · exact .none
        · have le := hI.high.is e3
          refine End.below_some ?_
          rw [Num.add_value, one]
          rw [Num.neg_value] at le ⊢
          rw [hj] at le ne ⊢
          have le : i ≤ j := Rat.intCast_le_intCast.mp (Rat.neg_le_neg_iff.mp le)
          have ne : i ≠ j := fun z => ne (congrArg _ z)
          rw [← Rat.intCast_neg, ← Rat.intCast_neg, ← Rat.intCast_add]
          exact Rat.intCast_le_intCast.mpr (by omega)

theorem differ_holds (h : A.Holds y a) (k : B.Holds y b) (ne : a ≠ b) : (differ A B).Holds y :=
  fun X hX => by
    obtain ⟨I, e, hI⟩ := h.image X hX
    obtain ⟨J, e', hJ⟩ := k.image X hX
    dsimp only [Claim.differ]
    rw [e, e']
    obtain ⟨Z, e, hZ⟩ := beside_holds h hI hJ ne X hX
    dsimp only
    rw [e]
    exact ⟨beside_holds k hJ hI ne.symm Z hZ, rfl, nofun⟩

theorem zero_holds (h : A.Holds y 0) : (zero A).Holds y :=
  same_holds h (Number.constant_holds .zero)

end Claim

end Problema.General.Bounds
