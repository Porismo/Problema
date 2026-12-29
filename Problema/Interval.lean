import Problema.General
/-!
Intervals of exact numbers, with which `Problema.Bounds` finds out where the values of a name can
lie. An end of an interval can be missing. The upper end is kept as a lower end of the negated
number, so that every fact about upper ends is a fact about lower ends.

The kernel calculates all this for many rows. So the functions use the recursors of their types and
the integer functions that Lean has for the kernel, and every number is calculated at once where it
is kept.
-/

namespace Problema.General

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

theorem cast_min (i j : Int) : ((min i j : Int) : Rat) = min (i : Rat) j := by
  rw [Rat.min_def, Int.min_def]
  simp only [Rat.intCast_le_intCast]
  split <;> rfl

theorem cast_max (i j : Int) : ((max i j : Int) : Rat) = max (i : Rat) j := by
  rw [Rat.max_def, Int.max_def]
  simp only [Rat.intCast_le_intCast]
  split <;> rfl

namespace Bounds

/-- `if` on a truth value. The kernel decides it in one step. -/
scoped macro "if% " b:term " then " x:term " else " y:term : term =>
  `(Bool.rec (motive := fun _ => _) $y $x $b)

/-- Calculate `n`, then go on. -/
noncomputable def natural {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (f 0) (fun m _ => f (Nat.succ m)) n

noncomputable def integer {α : Type} (i : Int) (f : Int → α) : α :=
  Int.rec (fun n => natural n fun n => f (.ofNat n)) (fun n => natural n fun n => f (.negSucc n)) i

/-! ### Numbers -/

/-- An exact number. `part n d` is `n / (d + 1)`. -/
inductive Num where
  | int (i : Int)
  | part (n : Int) (d : Nat)

namespace Num

def zero : Num := .int 0
def one : Num := .int 1

noncomputable def top (a : Num) : Int := a.rec (fun i => i) fun n _ => n
noncomputable def bottom (a : Num) : Nat := a.rec (fun _ => 1) fun _ d => Nat.succ d

/-- `n / d` in lowest terms. -/
noncomputable def make (n : Int) (d : Nat) : Num :=
  let g := Nat.gcd (Int.natAbs_k n) d
  if% Nat.ble (Nat.div d g) 1 then .int (Int.ediv_k n (.ofNat g))
  else .part (Int.ediv_k n (.ofNat g)) (Nat.pred (Nat.div d g))

noncomputable def addParts (a b : Num) : Num :=
  make (Int.add_k (Int.mul_k a.top (.ofNat b.bottom)) (Int.mul_k b.top (.ofNat a.bottom)))
    (Nat.mul a.bottom b.bottom)

noncomputable def add (a b : Num) : Num :=
  a.rec (fun i => b.rec (fun j => .int (Int.add_k i j)) fun n d => addParts (.int i) (.part n d))
    fun n d => addParts (.part n d) b

noncomputable def mulParts (a b : Num) : Num :=
  make (Int.mul_k a.top b.top) (Nat.mul a.bottom b.bottom)

noncomputable def mul (a b : Num) : Num :=
  a.rec (fun i => b.rec (fun j => .int (Int.mul_k i j)) fun n d => mulParts (.int i) (.part n d))
    fun n d => mulParts (.part n d) b

noncomputable def neg (a : Num) : Num :=
  a.rec (fun i => .int (Int.neg_k i)) fun n d => .part (Int.neg_k n) d

noncomputable def leParts (a b : Num) : Bool :=
  Int.ble' (Int.mul_k a.top (.ofNat b.bottom)) (Int.mul_k b.top (.ofNat a.bottom))

noncomputable def le (a b : Num) : Bool :=
  a.rec (fun i => b.rec (fun j => Int.ble' i j) fun n d => leParts (.int i) (.part n d))
    fun n d => leParts (.part n d) b

noncomputable def positive (a : Num) : Bool := Int.rec (fun n => Nat.blt 0 n) (fun _ => false) a.top
noncomputable def nonneg (a : Num) : Bool := Int.rec (fun _ => true) (fun _ => false) a.top

/-- `1 / a`, if `a` is not 0. -/
noncomputable def inverse (a : Num) : Num :=
  make (Int.rec (fun _ => .ofNat a.bottom) (fun _ => Int.neg_k (.ofNat a.bottom)) a.top)
    (Int.natAbs_k a.top)

/-- The least integer that is not below `a`. -/
noncomputable def ceil (a : Num) : Num :=
  a.rec (fun i => .int i) fun n d =>
    .int (Int.neg_k (Int.ediv_k (Int.neg_k n) (.ofNat (Nat.succ d))))

noncomputable def pow (a : Num) (n : Nat) : Num :=
  a.rec (fun i => .int (Int.pow_k i n)) fun m d =>
    .part (Int.pow_k m n) (Nat.pred (Nat.pow (Nat.succ d) n))

noncomputable def whole (a : Num) : Bool := a.rec (fun _ => true) fun _ _ => false

/-- Calculate the number, then go on. -/
noncomputable def force {α : Type} (a : Num) (f : Num → α) : α :=
  a.rec (fun i => integer i fun i => f (.int i))
    fun n d => integer n fun n => natural d fun d => f (.part n d)

/-- A value as a number, if it is one in its only form. -/
noncomputable def of (v : Value) : Option Num :=
  v.rec (fun i => some (.int i))
    (fun q => if% Nat.beq q.den 1 then none else some (.part q.num (Nat.pred q.den)))
    (fun _ => none) fun _ => none

/-- The number as a value. -/
noncomputable def written (a : Num) : Value :=
  a.rec (fun i => .int i) fun n d => .number (mkRat n (Nat.succ d))

end Num

/-! ### Ends -/

/-- A number that is not above the numbers of an interval, if there is one. -/
abbrev End := Option Num

namespace End

noncomputable def add (a b : End) : End :=
  a.rec none fun a => b.rec none fun b => some (a.add b)

/-- The greater one. Both are ends of the same interval. -/
noncomputable def both (a b : End) : End :=
  a.rec b fun a => b.rec (some a) fun b => if% a.le b then some b else some a

/-- The smaller one. It is an end of both intervals. -/
noncomputable def either (a b : End) : End :=
  a.rec none fun a => b.rec none fun b => if% a.le b then some a else some b

noncomputable def map (f : Num → Num) (a : End) : End := a.rec none fun a => some (f a)

noncomputable def force {α : Type} (a : End) (f : End → α) : α :=
  a.rec (f none) fun a => a.force fun a => f (some a)

noncomputable def nonneg (a : End) : Bool := a.rec false Num.nonneg
noncomputable def positive (a : End) : Bool := a.rec false Num.positive

/-- The end allows the number. -/
noncomputable def allows (a : End) (b : Num) : Bool := a.rec true fun a => a.le b

/-- The end is the number. -/
noncomputable def is (a : End) (b : Num) : Bool :=
  a.rec false fun a => if% a.le b then b.le a else false

end End

/-! ### Intervals -/

/-- The numbers `q` with `low ≤ q` and `high ≤ -q`. If `whole` is true, they are integers. -/
structure Interval where
  low : End
  high : End
  whole : Bool

namespace Interval

def everything : Interval := ⟨none, none, false⟩
noncomputable def point (a : Num) : Interval := ⟨some a, some a.neg, a.whole⟩

/-- The integers from `-1` to `1`, and the numbers between them. -/
def unit : Interval := ⟨some (.int (-1)), some (.int (-1)), false⟩

noncomputable def neg (I : Interval) : Interval := ⟨I.high, I.low, I.whole⟩

noncomputable def add (I J : Interval) : Interval :=
  ⟨I.low.add J.low, I.high.add J.high, if% I.whole then J.whole else false⟩

/-- An interval with the numbers of both. -/
noncomputable def join (I J : Interval) : Interval :=
  ⟨I.low.either J.low, I.high.either J.high, if% I.whole then J.whole else false⟩

/-- No number lies in the interval. -/
noncomputable def empty (I : Interval) : Bool :=
  I.low.rec false fun a => I.high.rec false fun b => (a.add b).positive

/-- The number that the interval has, if there is only one. -/
noncomputable def pointed (I : Interval) : Option Num :=
  I.low.rec none fun a => I.high.rec none fun b => if% (a.add b).nonneg then some a else none

noncomputable def allows (I : Interval) (a : Num) : Bool :=
  if% I.low.allows a then I.high.allows a.neg else false

/-- Only 0 is in the interval. -/
noncomputable def zero (I : Interval) : Bool := if% I.low.nonneg then I.high.nonneg else false

/-- 0 is not in the interval. -/
noncomputable def apart (I : Interval) : Bool := if% I.low.positive then true else I.high.positive

/-- The least product of a number `p ≥ 0` in `I` and a number in `J`. -/
noncomputable def lowest (I J : Interval) : End :=
  J.low.rec none fun c =>
    if% c.nonneg then I.low.rec none fun a => some (a.mul c)
    else I.high.rec none fun b => some (b.mul c).neg

/-- The least product of numbers in two intervals that have numbers on both sides of 0. -/
noncomputable def mixed (I J : Interval) : End :=
  I.low.rec none fun a => J.high.rec none fun d => I.high.rec none fun b => J.low.rec none fun c =>
    End.either (some (a.mul d).neg) (some (b.mul c).neg)

noncomputable def least (I J : Interval) : End :=
  if% I.low.nonneg then lowest I J
  else if% I.high.nonneg then lowest I.neg J.neg
  else if% J.low.nonneg then lowest J I
  else if% J.high.nonneg then lowest J.neg I.neg
  else mixed I J

noncomputable def mul (I J : Interval) : Interval :=
  if% I.zero then point .zero else if% J.zero then point .zero else
  ⟨least I J, least I.neg J, if% I.whole then J.whole else false⟩

/-- The numbers `1 / q` for `q > 0` in the interval, if there is such a `q`. -/
noncomputable def under (I : Interval) : Option Interval :=
  if% I.high.nonneg then none else some
    ⟨I.high.rec (some .zero) fun b => some b.inverse.neg,
     if% I.low.positive then I.low.map fun a => a.inverse.neg
     else if% I.whole then some (.int (-1)) else none, false⟩

/-- The numbers `1 / q` for `q ≠ 0` in the interval, if there is such a `q`. -/
noncomputable def inverse (I : Interval) : Option Interval :=
  if% I.low.nonneg then under I
  else if% I.high.nonneg then (under I.neg).rec none fun J => some J.neg
  else if% I.whole then some unit else some everything

/-- The numbers `q` such that `q * p` is in `T` for some `p` in `J`, if there are any. -/
noncomputable def quotient (T J : Interval) : Option Interval :=
  if% (if% T.apart then true else J.apart) then J.inverse.rec none fun K => some (T.mul K)
  else some everything

/-- The numbers of `I` that are in `T`. The ends of integers are rounded. -/
noncomputable def shrink (I T : Interval) : Interval :=
  if% I.whole then ⟨I.low.both (T.low.map Num.ceil), I.high.both (T.high.map Num.ceil), true⟩
  else ⟨I.low.both T.low, I.high.both T.high, T.whole⟩

/-- Calculate the ends, then go on. -/
noncomputable def force {α : Type} (I : Interval) (f : Interval → α) : α :=
  I.low.force fun l => I.high.force fun h => f ⟨l, h, I.whole⟩

end Interval

/-! ### Powers and roots -/

/-- Steps of Newton towards the integer part of a root. Nothing depends on where they end: the
result is tested. -/
noncomputable def newton (n h : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x =>
    natural (Nat.div (Nat.add (Nat.mul (Nat.pred n) x) (Nat.div h (Nat.pow x (Nat.pred n)))) n)
      fun y => if% Nat.ble x y then x else newton n h k y

noncomputable def root (n h : Nat) : Nat :=
  if% Nat.ble h 0 then 0 else
    newton n h (Nat.succ (Nat.log2 h)) (Nat.pow 2 (Nat.succ (Nat.div (Nat.log2 h) n)))

/-- `N` with `(w * d) ^ n = N` exactly if `w ^ n = a`, where `d` is the denominator of `a ≥ 0`. -/
noncomputable def scaled (n : Nat) (a : Num) : Nat :=
  Nat.mul (Int.natAbs_k a.top) (Nat.pow a.bottom (Nat.pred n))

/-- `b / d`, where `d` is the denominator of `a`. -/
noncomputable def over (b : Nat) (a : Num) : Num :=
  a.rec (fun _ => .int (.ofNat b)) fun _ d => .make (.ofNat b) (Nat.succ d)

/-- The number `w ≥ 0` with `w ^ n = a`, if there is one. -/
noncomputable def exactRoot (n : Nat) (a : Num) : Option Interval :=
  natural (scaled n a) fun N => natural (root n N) fun b =>
    if% Nat.beq (Nat.pow b n) N then some (.point (over b a))
    else if% (if% Nat.ble (Nat.pow b n) N then Nat.blt N (Nat.pow (Nat.succ b) n) else false)
      then none
    else some .everything

/-- A number above every `w ≥ 0` with `w ^ n ≤ a`. If `whole` is true, `w` and `a` are integers. -/
noncomputable def rootAbove (n : Nat) (whole : Bool) (a : Num) : Option Num :=
  natural (scaled n a) fun N => natural (root n N) fun b =>
    if% Nat.ble (Nat.pow (Nat.succ b) n) N then none
    else if% (if% whole then true else Nat.beq (Nat.pow b n) N) then some (over b a)
    else some (over (Nat.succ b) a)

/-- A number below every `w ≥ 0` with `a ≤ w ^ n`. -/
noncomputable def rootBelow (n : Nat) (whole : Bool) (a : Num) : Option Num :=
  natural (scaled n a) fun N => natural (root n N) fun b =>
    if% Nat.ble (Nat.pow b n) N then
      if% (if% whole then Nat.blt (Nat.pow b n) N else false) then some (over (Nat.succ b) a)
      else some (over b a)
    else none

/-- The numbers `w ≥ 0` with `w ^ n` in `T`, if there are any. -/
noncomputable def roots (n : Nat) (whole : Bool) (T : Interval) : Option Interval :=
  if% Nat.beq n 1 then some T
  else if% T.high.positive then none
  else T.pointed.rec
    (let round (a : Num) : Num := if% whole then a.ceil else a
     some ⟨if% T.low.positive then T.low.rec none fun a => rootBelow n whole (round a)
        else some .zero,
      T.high.rec none fun b => (rootAbove n whole (round b).neg).rec none fun a => some a.neg,
      false⟩)
    (exactRoot n)

/-- The values of `|q| ^ n`, if `even` is true, or of `q ^ n` for an odd number `n`. -/
noncomputable def Interval.power (even : Bool) (n : Nat) (I : Interval) : Interval :=
  let up (a : End) : End := a.rec none fun a => some (a.pow n)
  let down (a : End) : End := a.rec none fun a => some (a.neg.pow n).neg
  if% even then
    if% I.low.nonneg then ⟨up I.low, down I.high, I.whole⟩
    else if% I.high.nonneg then ⟨up I.high, down I.low, I.whole⟩
    else ⟨some .zero, (down I.low).either (down I.high), I.whole⟩
  else ⟨up I.low, up I.high, I.whole⟩

/-! ### Boxes -/

/-- An interval for each of some names. -/
abbrev Box := List (Nat × Interval)

namespace Box

noncomputable def find (X : Box) (n : Nat) : Interval :=
  X.rec .everything fun p _ rest => if% Nat.beq p.1 n then p.2 else rest

/-- The value of the name `n` is in `T`, too. There is no box if this is impossible. -/
noncomputable def cut (n : Nat) (T : Interval) (X : Box) : Option Box :=
  X.rec (some []) fun p X rest =>
    if% Nat.beq p.1 n then
      (p.2.shrink T).force fun J => if% J.empty then none else some ((p.1, J) :: X)
    else rest.rec none fun X => some (p :: X)

/-- A box with the rows of both. -/
noncomputable def hull (X Y : Option Box) : Option Box :=
  X.rec Y fun X => Y.rec (some X) fun Y => some <| X.zipWith (fun a b =>
    (a.1, if% Nat.beq a.1 b.1 then a.2.join b.2 else .everything)) Y

end Box

/-! ### What the numbers are -/

theorem natural_eq {α : Type} (n : Nat) (f : Nat → α) : natural n f = f n := by cases n <;> rfl

theorem integer_eq {α : Type} (i : Int) (f : Int → α) : integer i f = f i := by
  cases i
  · exact natural_eq _ fun n => f (.ofNat n)
  · exact natural_eq _ fun n => f (.negSucc n)

namespace Num

/-- The number that is meant. -/
def value : Num → Rat
  | .int i => i
  | .part n d => mkRat n (d + 1)

theorem value_eq (a : Num) : a.value = mkRat a.top a.bottom := by
  cases a
  · exact (Rat.mkRat_one _).symm
  · rfl

theorem bottom_ne (a : Num) : a.bottom ≠ 0 := by cases a <;> exact Nat.succ_ne_zero _

theorem bottom_pos (a : Num) : (0 : Rat) < (a.bottom : Rat) :=
  Rat.natCast_pos.mpr (Nat.pos_of_ne_zero a.bottom_ne)

theorem value_bottom (a : Num) : a.value * (a.bottom : Rat) = (a.top : Rat) := by
  rw [value_eq, Rat.mkRat_eq_div, Rat.div_mul_cancel (Rat.ne_of_gt a.bottom_pos)]

theorem make_value (n : Int) {d : Nat} (h : d ≠ 0) : (make n d).value = mkRat n d := by
  have g : Nat.gcd n.natAbs d ≠ 0 := fun e => h (Nat.gcd_eq_zero_iff.mp e).2
  have hn : n / (Nat.gcd n.natAbs d : Nat) * (Nat.gcd n.natAbs d : Nat) = n :=
    Int.ediv_mul_cancel (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))
  have hd : d / Nat.gcd n.natAbs d * Nat.gcd n.natAbs d = d :=
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have e : mkRat n d = mkRat (n / (Nat.gcd n.natAbs d : Nat)) (d / Nat.gcd n.natAbs d) := by
    rw [← Rat.mkRat_mul_right (n := n / _) (d := d / _) g, hn, hd]
  have pos : d / Nat.gcd n.natAbs d ≠ 0 := fun e => h (by rw [← hd, e, Nat.zero_mul])
  rw [e, make, Int.natAbs_k_eq]
  dsimp only
  rw [Int.ediv_k_eq]
  cases c : Nat.ble (Nat.div d (Nat.gcd n.natAbs d)) 1
  · exact congrArg (mkRat _) (Nat.succ_pred_eq_of_ne_zero pos)
  · have : d / Nat.gcd n.natAbs d = 1 :=
      Nat.le_antisymm (Nat.le_of_ble_eq_true c) (Nat.pos_of_ne_zero pos)
    rw [this, Rat.mkRat_one]
    rfl

theorem addParts_value (a b : Num) : (addParts a b).value = a.value + b.value := by
  rw [addParts, Int.add_k_eq, Int.mul_k_eq, Int.mul_k_eq, a.value_eq, b.value_eq,
    Rat.mkRat_add_mkRat _ _ a.bottom_ne b.bottom_ne]
  exact make_value _ (Nat.mul_ne_zero a.bottom_ne b.bottom_ne)

theorem add_value (a b : Num) : (a.add b).value = a.value + b.value := by
  cases a
  · cases b
    · exact (congrArg Int.cast (Int.add_k_eq _ _)).trans (Rat.intCast_add _ _)
    · exact addParts_value _ _
  · exact addParts_value _ _

theorem mulParts_value (a b : Num) : (mulParts a b).value = a.value * b.value := by
  rw [mulParts, Int.mul_k_eq, a.value_eq, b.value_eq, Rat.mkRat_mul_mkRat]
  exact make_value _ (Nat.mul_ne_zero a.bottom_ne b.bottom_ne)

theorem mul_value (a b : Num) : (a.mul b).value = a.value * b.value := by
  cases a
  · cases b
    · exact (congrArg Int.cast (Int.mul_k_eq _ _)).trans (Rat.intCast_mul _ _)
    · exact mulParts_value _ _
  · exact mulParts_value _ _

theorem neg_value (a : Num) : a.neg.value = -a.value := by
  cases a
  · exact (congrArg Int.cast (Int.neg_k_eq _)).trans (Rat.intCast_neg _)
  · exact (congrArg (mkRat · _) (Int.neg_k_eq _)).trans (Rat.neg_mkRat _ _).symm

theorem lt_iff_top (a b : Num) :
    a.value < b.value ↔ a.top * (b.bottom : Int) < b.top * (a.bottom : Int) := by
  rw [← Rat.mul_lt_mul_right (Rat.mul_pos a.bottom_pos b.bottom_pos), ← Rat.mul_assoc,
    a.value_bottom, Rat.mul_comm (a.bottom : Rat), ← Rat.mul_assoc, b.value_bottom,
    ← Rat.intCast_natCast, ← Rat.intCast_natCast, ← Rat.intCast_mul, ← Rat.intCast_mul,
    Rat.intCast_lt_intCast]

theorem leParts_iff (a b : Num) : a.leParts b = true ↔ a.value ≤ b.value := by
  rw [← Rat.not_lt, lt_iff_top, leParts, Int.ble'_eq_true, Int.mul_k_eq, Int.mul_k_eq, Int.not_lt]
  rfl

theorem le_iff (a b : Num) : a.le b = true ↔ a.value ≤ b.value := by
  cases a
  · cases b
    · exact (Iff.of_eq (Int.ble'_eq_true _ _)).trans Rat.intCast_le_intCast.symm
    · exact leParts_iff _ _
  · exact leParts_iff _ _

theorem zero_value : zero.value = 0 := rfl
theorem one_value : one.value = 1 := rfl

theorem positive_iff (a : Num) : a.positive = true ↔ 0 < a.value := by
  rw [← Rat.mul_pos_iff_of_pos_right a.bottom_pos, value_bottom, Rat.intCast_pos, positive]
  cases a.top with
  | ofNat n => exact (Iff.of_eq Nat.blt_eq).trans Int.natCast_pos.symm
  | negSucc n =>
    exact ⟨nofun, fun h => absurd (Int.lt_trans h (Int.negSucc_lt_zero n)) (Int.lt_irrefl 0)⟩

theorem nonneg_iff (a : Num) : a.nonneg = true ↔ 0 ≤ a.value := by
  rw [← Rat.not_lt, ← Rat.mul_neg_iff_of_pos_right a.bottom_pos, value_bottom,
    Rat.intCast_neg_iff, Int.not_lt, nonneg]
  cases a.top with
  | ofNat n => exact ⟨fun _ => Int.natCast_nonneg n, fun _ => rfl⟩
  | negSucc n => exact ⟨nofun, fun h => absurd h (Int.not_le.mpr (Int.negSucc_lt_zero n))⟩

theorem not_nonneg {a : Num} (h : a.nonneg = false) : a.value < 0 :=
  Rat.not_le.mp fun k => by rw [(nonneg_iff a).mpr k] at h; nomatch h

theorem inverse_value (a : Num) (h : a.value ≠ 0) : a.inverse.value = a.value⁻¹ := by
  have top : a.top ≠ 0 := by
    intro e
    refine h ((Rat.mul_eq_zero.mp (a.value_bottom.trans ?_)).resolve_right
      (Rat.ne_of_gt a.bottom_pos))
    rw [e]; rfl
  rw [inverse, make_value _ (by rw [Int.natAbs_k_eq]; exact Int.natAbs_ne_zero.mpr top),
    Int.natAbs_k_eq, value_eq, ← Rat.divInt_ofNat a.top, Rat.inv_divInt]
  cases a.top with
  | ofNat n => exact (Rat.divInt_ofNat _ _).symm
  | negSucc n =>
    refine Eq.trans ?_ (Rat.divInt_neg' _ (n + 1 : Nat)).symm
    exact (congrArg (mkRat · _) (Int.neg_k_eq _)).trans (Rat.divInt_ofNat _ _).symm

theorem ceil_top (a : Num) : a.ceil = .int a.ceil.top := by cases a <;> rfl

/-- The least integer that is not below a number. -/
theorem ceil_le (a : Num) (i : Int) : a.ceil.top ≤ i ↔ a.value ≤ i := by
  cases a with
  | int j => exact Rat.intCast_le_intCast.symm
  | part n d =>
    rw [← Rat.not_lt, show (i : Rat) = (Num.int i).value from rfl, lt_iff_top, Int.not_lt]
    show Int.neg_k (Int.ediv_k (Int.neg_k n) (.ofNat (d + 1))) ≤ i ↔
      n * ((1 : Nat) : Int) ≤ i * ((d + 1 : Nat) : Int)
    rw [Int.neg_k_eq, Int.neg_k_eq, Int.ediv_k_eq, Int.natCast_one, Int.mul_one]
    show -(-n / ((d + 1 : Nat) : Int)) ≤ i ↔ _
    rw [show ∀ x : Int, -x ≤ i ↔ -i ≤ x by omega,
      Int.le_ediv_iff_mul_le (Int.natCast_pos.mpr (Nat.succ_pos d)), Int.neg_mul,
      Int.neg_le_neg_iff]

theorem ceil_value (a : Num) (i : Int) : a.ceil.value ≤ i ↔ a.value ≤ i := by
  rw [ceil_top, ← a.ceil_le]
  exact Rat.intCast_le_intCast

theorem le_ceil (a : Num) : a.value ≤ a.ceil.value := by
  rw [ceil_top]
  exact (a.ceil_le _).mp (Int.le_refl _)

theorem pow_value (a : Num) (n : Nat) : (a.pow n).value = a.value ^ n := by
  cases a with
  | int i => exact (congrArg Int.cast (Int.pow_k_eq i n)).trans (Rat.intCast_pow i n)
  | part m d =>
    refine (congrArg (mkRat _) (Nat.succ_pred_eq_of_pos (Nat.pow_pos (Nat.succ_pos d)))).trans ?_
    show mkRat (Int.pow_k m n) ((d + 1) ^ n) = mkRat m (d + 1) ^ n
    rw [Int.pow_k_eq]
    induction n with
    | zero => rw [Int.pow_zero, Nat.pow_zero, Rat.pow_zero, Rat.mkRat_one]; rfl
    | succ n ih => rw [Rat.pow_succ, ← ih, Rat.mkRat_mul_mkRat, Int.pow_succ, Nat.pow_succ]

theorem whole_value {a : Num} (h : a.whole = true) : ∃ i : Int, a.value = i := by
  cases a
  · exact ⟨_, rfl⟩
  · nomatch h

theorem force_eq {α : Type} (a : Num) (f : Num → α) : a.force f = f a := by
  cases a with
  | int i => exact integer_eq i fun i => f (.int i)
  | part n d =>
    exact (integer_eq n fun n => natural d fun d => f (.part n d)).trans
      (natural_eq d fun d => f (.part n d))

theorem of_some {v : Value} {a : Num} (h : of v = some a) : v = .number a.value := by
  cases v with
  | int i => cases h; exact (number_int i).symm
  | ratio q =>
    unfold of at h
    dsimp only at h
    cases e : Nat.beq q.den 1 <;> rw [e] at h <;> cases h
    have value : (part q.num (Nat.pred q.den)).value = q :=
      (congrArg (mkRat _) (Nat.succ_pred_eq_of_ne_zero q.den_nz)).trans (Rat.mkRat_self q)
    rw [value, Value.number, ite_eq_right (Nat.ne_of_beq_eq_false e)]
  | bit b => nomatch h
  | word w => nomatch h

theorem written_eq (a : Num) : a.written = .number a.value := by
  cases a with
  | int i => exact (number_int i).symm
  | part n d => rfl

end Num

theorem if_and {a b : Bool} (h : (if% a then b else false) = true) : a = true ∧ b = true := by
  cases a
  · nomatch h
  · exact ⟨rfl, h⟩

/-! ### Ends -/

theorem same_le {p q : Rat} (h : p = q) : p ≤ q := h ▸ Rat.le_refl

namespace End

/-- The end is not above `q`. -/
def Below (a : End) (q : Rat) : Prop := ∀ x, a = some x → x.value ≤ q

variable {a b : End} {p q : Rat}

theorem below_some {x : Num} (h : x.value ≤ q) : Below (some x) q := fun _ e => by cases e; exact h

theorem Below.get {x : Num} (h : Below (some x) q) : x.value ≤ q := h x rfl

theorem Below.none : Below none q := nofun

theorem Below.trans (h : a.Below p) (k : p ≤ q) : a.Below q := fun x e => Rat.le_trans (h x e) k

theorem Below.add (h : a.Below p) (k : b.Below q) : (a.add b).Below (p + q) := by
  cases a with
  | none => exact .none
  | some a =>
    cases b with
    | none => exact .none
    | some b =>
      refine below_some ?_
      rw [Num.add_value]
      exact Rat.le_trans (Rat.add_le_add_right.mpr h.get) (Rat.add_le_add_left.mpr k.get)

theorem Below.both (h : a.Below q) (k : b.Below q) : (a.both b).Below q := by
  cases a with
  | none => exact k
  | some a =>
    cases b with
    | none => exact h
    | some b =>
      unfold End.both
      dsimp only
      cases a.le b
      · exact h
      · exact k

theorem Below.either_left (h : a.Below q) (b : End) : (a.either b).Below q := by
  cases a with
  | none => exact .none
  | some a =>
    cases b with
    | none => exact .none
    | some b =>
      unfold End.either
      dsimp only
      cases e : a.le b
      · refine below_some (Rat.le_trans (Rat.le_of_lt (Rat.not_le.mp fun k => ?_)) h.get)
        rw [(Num.le_iff _ _).mpr k] at e
        nomatch e
      · exact h

theorem Below.either_right (h : b.Below q) (a : End) : (a.either b).Below q := by
  cases a with
  | none => exact .none
  | some a =>
    cases b with
    | none => exact .none
    | some b =>
      unfold End.either
      dsimp only
      cases e : a.le b
      · exact h
      · exact below_some (Rat.le_trans ((Num.le_iff _ _).mp e) h.get)

theorem Below.map (f : Num → Num) (h : ∀ x : Num, x.value ≤ p → (f x).value ≤ q) (k : a.Below p) :
    (a.map f).Below q := by
  cases a with
  | none => exact .none
  | some a => exact below_some (h a k.get)

/-- An end of integers can be rounded up. -/
theorem Below.ceil {i : Int} (h : a.Below i) : (a.map Num.ceil).Below i :=
  h.map _ fun x => (x.ceil_value i).mpr

theorem force_eq {α : Type} (a : End) (f : End → α) : a.force f = f a := by
  cases a
  · rfl
  · exact Num.force_eq _ fun a => f (some a)

theorem Below.nonneg (h : a.Below q) (e : a.nonneg = true) : 0 ≤ q := by
  cases a with
  | none => nomatch e
  | some a => exact Rat.le_trans ((Num.nonneg_iff a).mp e) h.get

theorem Below.positive (h : a.Below q) (e : a.positive = true) : 0 < q := by
  cases a with
  | none => nomatch e
  | some a => exact Std.lt_of_lt_of_le ((Num.positive_iff a).mp e) h.get

theorem Below.allows {x : Num} (h : a.Below x.value) : a.allows x = true := by
  cases a with
  | none => rfl
  | some a => exact (Num.le_iff _ _).mpr h.get

theorem Below.is {x : Num} (h : a.Below q) (e : a.is x = true) : x.value ≤ q := by
  cases a with
  | none => nomatch e
  | some a => exact Rat.le_trans ((Num.le_iff _ _).mp (if_and e).2) h.get

end End

/-! ### Intervals -/

/-- An integer. -/
def Whole (q : Rat) : Prop := ∃ i : Int, q = i

namespace Whole
variable {p q : Rat}

theorem add : Whole p → Whole q → Whole (p + q) := by
  rintro ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, (Rat.intCast_add i j).symm⟩
theorem mul : Whole p → Whole q → Whole (p * q) := by
  rintro ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i * j, (Rat.intCast_mul i j).symm⟩
theorem neg : Whole p → Whole (-p) := by
  rintro ⟨i, rfl⟩; exact ⟨-i, (Rat.intCast_neg i).symm⟩
theorem pow (n : Nat) : Whole p → Whole (p ^ n) := by
  rintro ⟨i, rfl⟩; exact ⟨i ^ n, (Rat.intCast_pow i n).symm⟩
theorem abs : Whole p → Whole p.abs := by
  intro h
  rcases Rat.le_total (a := 0) (b := p) with k | k
  · rwa [Rat.abs_of_nonneg k]
  · rw [Rat.abs_of_nonpos k]; exact h.neg
theorem zero : Whole 0 := ⟨0, rfl⟩
theorem one : Whole 1 := ⟨1, rfl⟩

end Whole

namespace Interval

/-- The number is in the interval. -/
structure Has (I : Interval) (q : Rat) : Prop where
  low : I.low.Below q
  high : I.high.Below (-q)
  whole : I.whole = true → Whole q

variable {I J T : Interval} {p q : Rat}

theorem Has.everything : everything.Has q := ⟨.none, .none, nofun⟩

theorem Has.point (a : Num) : (point a).Has a.value :=
  ⟨End.below_some Rat.le_refl, End.below_some (a.neg_value ▸ Rat.le_refl), Num.whole_value⟩

theorem Has.eq_of_point {a : Num} (h : (Interval.point a).Has q) : q = a.value := by
  refine Rat.le_antisymm ?_ h.low.get
  have := h.high.get
  rwa [Num.neg_value, Rat.neg_le_neg_iff] at this

theorem Has.neg (h : I.Has q) : I.neg.Has (-q) :=
  ⟨h.high, (Rat.neg_neg q).symm ▸ h.low, fun w => (h.whole w).neg⟩

theorem Has.add (h : I.Has p) (k : J.Has q) : (I.add J).Has (p + q) where
  low := h.low.add k.low
  high := Rat.neg_add ▸ h.high.add k.high
  whole w := (h.whole (if_and w).1).add (k.whole (if_and w).2)

theorem Has.join_left (h : I.Has q) (J : Interval) : (I.join J).Has q :=
  ⟨h.low.either_left _, h.high.either_left _, fun w => h.whole (if_and w).1⟩

theorem Has.join_right (h : J.Has q) (I : Interval) : (I.join J).Has q :=
  ⟨h.low.either_right _, h.high.either_right _, fun w => h.whole (if_and w).2⟩

theorem ends_cross {a b q : Rat} (h : 0 ≤ a + b) (k : b ≤ -q) : q ≤ a := by grind

theorem Has.empty (h : I.Has q) : I.empty = false := by
  obtain ⟨low, high, whole⟩ := I
  cases low with
  | none => rfl
  | some a =>
    cases high with
    | none => rfl
    | some b =>
      refine Bool.eq_false_iff.mpr fun e => ?_
      have pos := (Num.positive_iff _).mp e
      rw [Num.add_value] at pos
      have := (h.low.add h.high).trans (same_le (Rat.add_neg_cancel q))
      exact Rat.not_le.mpr pos (Num.add_value a b ▸ this.get)

theorem Has.pointed {a : Num} (h : I.Has q) (e : I.pointed = some a) : q = a.value := by
  obtain ⟨low, high, whole⟩ := I
  cases low with
  | none => nomatch e
  | some x =>
    cases high with
    | none => nomatch e
    | some y =>
      unfold Interval.pointed at e
      dsimp only at e
      cases k : (x.add y).nonneg <;> rw [k] at e <;> cases e
      have := (Num.nonneg_iff _).mp k
      rw [Num.add_value] at this
      exact Rat.le_antisymm (ends_cross this h.high.get) h.low.get

theorem Has.allows {a : Num} (h : I.Has a.value) : I.allows a = true := by
  unfold Interval.allows
  rw [h.low.allows]
  exact End.Below.allows (a.neg_value ▸ h.high)

theorem Has.zero (h : I.Has q) (e : I.zero = true) : q = 0 := by
  have := Rat.neg_le_neg (h.high.nonneg (if_and e).2)
  rw [Rat.neg_neg] at this
  exact Rat.le_antisymm this (h.low.nonneg (if_and e).1)

theorem Has.apart (h : I.Has q) (e : I.apart = true) : q ≠ 0 := by
  unfold Interval.apart at e
  cases k : I.low.positive <;> rw [k] at e
  · rintro rfl
    exact Rat.lt_irrefl (h.high.positive e)
  · exact Rat.ne_of_gt (h.low.positive k)

/-! ### Products -/

/-- The product of two lower ends, where `p` and `c` are not negative. -/
theorem product_low {a c p q : Rat} (h : a ≤ p) (hp : 0 ≤ p) (hc : 0 ≤ c) (k : c ≤ q) :
    a * c ≤ p * q :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h hc) (Rat.mul_le_mul_of_nonneg_left k hp)

/-- The product of an upper end and a negative lower end. -/
theorem product_high {b c p q : Rat} (h : b ≤ -p) (hp : 0 ≤ p) (hc : c ≤ 0) (k : c ≤ q) :
    -(b * c) ≤ p * q := by
  have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.neg_le_neg h) (Rat.neg_le_neg hc)
  have h2 := Rat.mul_le_mul_of_nonneg_left k hp
  grind

theorem Has.lowest (h : I.Has p) (hp : 0 ≤ p) (k : J.Has q) : (lowest I J).Below (p * q) := by
  obtain ⟨a, b, _⟩ := I
  obtain ⟨c, d, _⟩ := J
  cases c with
  | none => exact .none
  | some c =>
    unfold Interval.lowest
    dsimp only
    cases e : c.nonneg
    · cases b with
      | none => exact .none
      | some b =>
        refine End.below_some ?_
        rw [Num.neg_value, Num.mul_value]
        exact product_high h.high.get hp (Rat.le_of_lt (Num.not_nonneg e)) k.low.get
    · cases a with
      | none => exact .none
      | some a =>
        refine End.below_some ?_
        rw [Num.mul_value]
        exact product_low h.low.get hp ((Num.nonneg_iff _).mp e) k.low.get

/-- If both factors can have both signs, one of the products of opposite ends is least. -/
theorem mixed_low {a b c d p q : Rat} (ha : a ≤ p) (hb : b ≤ -p) (hc : c ≤ q) (hd : d ≤ -q)
    (c0 : c ≤ 0) (d0 : d ≤ 0) : -(a * d) ≤ p * q ∨ -(b * c) ≤ p * q := by
  rcases Rat.le_total (a := 0) (b := p) with hp | hp
  · exact .inr (product_high hb hp c0 hc)
  · have := product_high (p := -p) (q := -q) (b := a) (by rwa [Rat.neg_neg])
      (Rat.neg_le_neg hp) d0 hd
    exact .inl (by rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at this)

theorem Has.mixed (h : I.Has p) (k : J.Has q) (c0 : J.low.nonneg = false)
    (d0 : J.high.nonneg = false) : (mixed I J).Below (p * q) := by
  obtain ⟨a, b, _⟩ := I
  obtain ⟨c, d, _⟩ := J
  cases a with
  | none => exact .none
  | some a =>
  cases d with
  | none => exact .none
  | some d =>
  cases b with
  | none => exact .none
  | some b =>
  cases c with
  | none => exact .none
  | some c =>
    show End.Below (End.either (some (a.mul d).neg) (some (b.mul c).neg)) _
    rcases mixed_low h.low.get h.high.get k.low.get k.high.get (Rat.le_of_lt (Num.not_nonneg c0))
      (Rat.le_of_lt (Num.not_nonneg d0)) with h | h
    · refine End.Below.either_left (End.below_some ?_) _
      rwa [Num.neg_value, Num.mul_value]
    · refine End.Below.either_right (End.below_some ?_) _
      rwa [Num.neg_value, Num.mul_value]

theorem Has.least (h : I.Has p) (k : J.Has q) : (least I J).Below (p * q) := by
  unfold Interval.least
  cases e1 : I.low.nonneg
  · cases e2 : I.high.nonneg
    · cases e3 : J.low.nonneg
      · cases e4 : J.high.nonneg
        · exact h.mixed k e3 e4
        · have := k.neg.lowest (k.high.nonneg e4) h.neg
          rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.mul_comm] at this
      · exact Rat.mul_comm q p ▸ k.lowest (k.low.nonneg e3) h
    · have := h.neg.lowest (h.high.nonneg e2) k.neg
      rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at this
  · exact h.lowest (h.low.nonneg e1) k

theorem Has.mul (h : I.Has p) (k : J.Has q) : (I.mul J).Has (p * q) := by
  unfold Interval.mul
  cases e1 : I.zero
  · cases e2 : J.zero
    · refine ⟨h.least k, ?_, fun w => (h.whole (if_and w).1).mul (k.whole (if_and w).2)⟩
      exact Rat.neg_mul p q ▸ h.neg.least k
    · rw [k.zero e2, Rat.mul_zero]; exact .point .zero
  · rw [h.zero e1, Rat.zero_mul]; exact .point .zero

/-! ### Quotients -/

theorem inverse_le {a b : Rat} (ha : 0 < a) (h : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb := Std.lt_of_lt_of_le ha h
  have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (Rat.mul_pos (Rat.inv_pos.mpr ha)
    (Rat.inv_pos.mpr hb)))
  have h1 := Rat.inv_mul_cancel a (Rat.ne_of_gt ha)
  have h2 := Rat.inv_mul_cancel b (Rat.ne_of_gt hb)
  grind

theorem neg_inverse (q : Rat) : (-q)⁻¹ = -q⁻¹ := by
  by_cases h : q = 0
  · rw [h, Rat.neg_zero, Rat.inv_zero, Rat.neg_zero]
  · refine Rat.inv_eq_of_mul_eq_one ?_
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.mul_inv_cancel q h]

theorem whole_inverse {q : Rat} (h : Whole q) (hq : 0 < q) : q⁻¹ ≤ 1 := by
  obtain ⟨i, rfl⟩ := h
  have : (1 : Rat) ≤ (i : Int) := Rat.intCast_le_intCast.mpr (Rat.intCast_pos.mp hq)
  exact Rat.le_trans (inverse_le (by decide) this)
    (same_le (Rat.inv_eq_of_mul_eq_one (Rat.mul_one 1)))

theorem whole_unit {q : Rat} (h : Whole q) (hq : q ≠ 0) : -1 ≤ q⁻¹ ∧ -1 ≤ -q⁻¹ := by
  have one : (-1 : Rat) ≤ 0 := by decide
  rcases Rat.le_total (a := 0) (b := q) with k | k
  · have hq := Std.lt_of_le_of_ne k hq.symm
    exact ⟨Rat.le_trans one (Rat.le_of_lt (Rat.inv_pos.mpr hq)),
      Rat.neg_le_neg (whole_inverse h hq)⟩
  · have hq : 0 < -q := Rat.neg_lt_neg (Std.lt_of_le_of_ne k hq)
    have h1 := whole_inverse h.neg hq
    have h2 := Rat.inv_pos.mpr hq
    rw [neg_inverse] at h1 h2
    exact ⟨Rat.neg_le_iff.mp h1, Rat.le_trans one (Rat.le_of_lt h2)⟩

theorem Has.under (h : I.Has q) (hq : 0 < q) : ∃ J, I.under = some J ∧ J.Has q⁻¹ := by
  obtain ⟨a, b, w⟩ := I
  unfold Interval.under
  dsimp only
  cases e : b.nonneg
  · refine ⟨_, rfl, ?_, ?_, nofun⟩
    · cases b with
      | none => exact End.below_some (Rat.le_of_lt (Rat.inv_pos.mpr hq))
      | some b =>
        refine End.below_some ?_
        have hb := Num.not_nonneg e
        rw [Num.neg_value, Num.inverse_value _ (Rat.ne_of_lt hb), ← neg_inverse]
        exact Interval.inverse_le hq (Rat.le_neg_iff.mp h.high.get)
    · dsimp only
      cases e : a.positive
      · cases w
        · exact .none
        · exact End.below_some (Rat.neg_le_neg (whole_inverse (h.whole rfl) hq))
      · cases a with
        | none => nomatch e
        | some a =>
          refine End.below_some ?_
          have ha := (Num.positive_iff _).mp e
          rw [Num.neg_value, Num.inverse_value _ (Rat.ne_of_gt ha)]
          exact Rat.neg_le_neg (Interval.inverse_le ha h.low.get)
  · exact absurd (h.high.nonneg e) (Rat.not_le.mpr (Rat.neg_lt_neg hq))

theorem Has.inverse (h : I.Has q) (hq : q ≠ 0) : ∃ J, I.inverse = some J ∧ J.Has q⁻¹ := by
  unfold Interval.inverse
  cases e1 : I.low.nonneg
  · cases e2 : I.high.nonneg
    · cases e3 : I.whole
      · exact ⟨_, rfl, .everything⟩
      · have w := h.whole e3
        exact ⟨_, rfl, End.below_some (whole_unit w hq).1, End.below_some (whole_unit w hq).2,
          nofun⟩
    · obtain ⟨J, e, k⟩ := h.neg.under (Std.lt_of_le_of_ne (h.high.nonneg e2) fun z => hq (by grind))
      dsimp only
      rw [e]
      exact ⟨_, rfl, by simpa only [neg_inverse, Rat.neg_neg] using k.neg⟩
  · exact h.under (Std.lt_of_le_of_ne (h.low.nonneg e1) fun z => hq z.symm)

theorem Has.quotient (h : T.Has (q * p)) (k : J.Has p) : ∃ K, T.quotient J = some K ∧ K.Has q := by
  unfold Interval.quotient
  cases e : (if% T.apart then true else J.apart)
  · exact ⟨_, rfl, .everything⟩
  · have hp : p ≠ 0 := by
      cases e1 : T.apart
      · rw [e1] at e
        exact k.apart e
      · exact fun z => h.apart e1 (by rw [z, Rat.mul_zero])
    obtain ⟨K, e, k⟩ := k.inverse hp
    dsimp only
    rw [e]
    refine ⟨_, rfl, ?_⟩
    have := h.mul k
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel p hp, Rat.mul_one] at this

theorem Has.shrink (h : I.Has q) (k : T.Has q) : (I.shrink T).Has q := by
  unfold Interval.shrink
  cases e : I.whole
  · exact ⟨h.low.both k.low, h.high.both k.high, k.whole⟩
  · obtain ⟨i, rfl⟩ := h.whole e
    refine ⟨h.low.both k.low.ceil, h.high.both ?_, fun _ => ⟨i, rfl⟩⟩
    exact (Rat.intCast_neg i ▸ k.high : T.high.Below ((-i : Int) : Rat)).ceil

theorem force_eq {α : Type} (I : Interval) (f : Interval → α) : I.force f = f I :=
  (End.force_eq _ _).trans (End.force_eq _ _)

end Interval

/-! ### Powers -/

theorem mul_pow (a b : Rat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by rw [Rat.pow_zero, Rat.pow_zero, Rat.pow_zero, Rat.mul_one]
  | n + 1 => by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, mul_pow a b n]; grind

theorem pow_le {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => by rw [Rat.pow_zero, Rat.pow_zero]; exact Rat.le_refl
  | n + 1 => by
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Interval.product_low (pow_le ha h n) (Rat.pow_nonneg (Rat.le_trans ha h)) ha h

theorem pow_lt {a b : Rat} {n : Nat} (hn : n ≠ 0) (ha : 0 ≤ a) (h : a < b) : a ^ n < b ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_eq_add_one, Rat.pow_succ, Rat.pow_succ]
  have hb := Std.lt_of_le_of_lt ha h
  exact Std.lt_of_le_of_lt (Rat.mul_le_mul_of_nonneg_right (pow_le ha (Rat.le_of_lt h) m) ha)
    ((Rat.mul_lt_mul_left (Rat.pow_pos hb)).mpr h)

theorem le_of_pow {a b : Rat} {n : Nat} (hn : n ≠ 0) (hb : 0 ≤ b) (h : a ^ n ≤ b ^ n) : a ≤ b :=
  Rat.not_lt.mp fun k => Rat.not_lt.mpr h (pow_lt hn hb k)

theorem lt_of_pow {a b : Rat} {n : Nat} (hb : 0 ≤ b) (h : a ^ n < b ^ n) : a < b :=
  Rat.not_le.mp fun k => Rat.not_le.mpr h (pow_le hb k n)

theorem neg_pow_even (q : Rat) {n : Nat} (h : n % 2 = 0) : (-q) ^ n = q ^ n := by
  obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  induction m with
  | zero => rw [Nat.mul_zero, Rat.pow_zero, Rat.pow_zero]
  | succ m ih =>
    have ih := ih (Nat.mul_mod_right 2 m)
    rw [Nat.mul_succ]
    simp only [Rat.pow_succ, ih]
    grind

theorem neg_pow_odd (q : Rat) {n : Nat} (h : n % 2 = 1) : (-q) ^ n = -q ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Rat.pow_succ, Rat.pow_succ, neg_pow_even q (by omega), Rat.mul_neg]

theorem abs_pow_even (q : Rat) {n : Nat} (h : n % 2 = 0) : q.abs ^ n = q ^ n := by
  rcases Rat.le_total (a := 0) (b := q) with k | k
  · rw [Rat.abs_of_nonneg k]
  · rw [Rat.abs_of_nonpos k, neg_pow_even q h]

theorem pow_le_odd {a b : Rat} {n : Nat} (hn : n % 2 = 1) (h : a ≤ b) : a ^ n ≤ b ^ n := by
  rcases Rat.le_total (a := 0) (b := a) with ha | ha
  · exact pow_le ha h n
  · rcases Rat.le_total (a := 0) (b := b) with hb | hb
    · refine Rat.le_trans ?_ (Rat.pow_nonneg hb)
      have : 0 ≤ (-a) ^ n := Rat.pow_nonneg (Rat.neg_le_neg ha)
      rw [neg_pow_odd a hn] at this
      exact Rat.neg_le_neg_iff.mp this
    · have := pow_le (Rat.neg_le_neg hb) (Rat.neg_le_neg h) n
      rwa [neg_pow_odd a hn, neg_pow_odd b hn, Rat.neg_le_neg_iff] at this

namespace End
variable {a : End} {p q : Rat} {n : Nat}

/-- `a ^ n` for an end `a`. -/
theorem Below.raise (k : a.Below p) (h : ∀ x : Num, a = some x → x.value ^ n ≤ q) :
    (a.map fun x => x.pow n).Below q := by
  cases a with
  | none => exact Below.none
  | some a => exact below_some ((a.pow_value n).symm ▸ h a rfl)

/-- `(-a) ^ n` for an end `a`. -/
theorem Below.lower (k : a.Below p) (h : ∀ x : Num, a = some x → q ≤ (-x.value) ^ n) :
    (a.map fun x => (x.neg.pow n).neg).Below (-q) := by
  cases a with
  | none => exact Below.none
  | some a =>
    refine below_some ?_
    rw [Num.neg_value, Num.pow_value, Num.neg_value]
    exact Rat.neg_le_neg (h a rfl)

/-- An end that is not negative. -/
theorem Below.raise_nonneg (k : a.Below p) (e : a.nonneg = true) :
    (a.map fun x => x.pow n).Below (p ^ n) :=
  k.raise fun x hx => pow_le ((Num.nonneg_iff x).mp (by subst hx; exact e)) (k x hx) n

end End

namespace Interval
variable {I J T : Interval} {p q : Rat}

theorem Has.power_even (h : I.Has q) (n : Nat) : (I.power true n).Has (q.abs ^ n) := by
  unfold Interval.power
  dsimp only
  cases e1 : I.low.nonneg
  · cases e2 : I.high.nonneg
    · refine ⟨End.below_some (Rat.pow_nonneg Rat.abs_nonneg), ?_, fun w => (h.whole w).abs.pow n⟩
      rcases Rat.le_total (a := 0) (b := q) with k | k
      · rw [Rat.abs_of_nonneg k]
        exact (h.high.lower fun x hx => pow_le k (Rat.le_neg_iff.mp (h.high x hx)) n).either_right _
      · rw [Rat.abs_of_nonpos k]
        exact (h.low.lower fun x hx =>
          pow_le (Rat.neg_le_neg k) (Rat.neg_le_neg (h.low x hx)) n).either_left _
    · have k : 0 ≤ -q := h.high.nonneg e2
      have k' : q ≤ 0 := Rat.neg_le_neg_iff.mp k
      refine ⟨?_, ?_, fun w => (h.whole w).abs.pow n⟩ <;> rw [Rat.abs_of_nonpos k']
      · exact h.high.raise_nonneg e2
      · exact h.low.lower fun x hx => pow_le k (Rat.neg_le_neg (h.low x hx)) n
  · have k : 0 ≤ q := h.low.nonneg e1
    refine ⟨?_, ?_, fun w => (h.whole w).abs.pow n⟩ <;> rw [Rat.abs_of_nonneg k]
    · exact h.low.raise_nonneg e1
    · exact h.high.lower fun x hx => pow_le k (Rat.le_neg_iff.mp (h.high x hx)) n

theorem Has.power_odd (h : I.Has q) {n : Nat} (hn : n % 2 = 1) : (I.power false n).Has (q ^ n) := by
  refine ⟨h.low.raise fun x hx => pow_le_odd hn (h.low x hx), ?_, fun w => (h.whole w).pow n⟩
  rw [← neg_pow_odd q hn]
  exact h.high.raise fun x hx => pow_le_odd hn (h.high x hx)

end Interval

/-! ### Roots -/

theorem eq_of_pow {a b : Rat} {n : Nat} (hn : n ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ n = b ^ n) :
    a = b :=
  Rat.le_antisymm (le_of_pow hn hb (same_le h)) (le_of_pow hn ha (same_le h.symm))

theorem whole_of_pow {u : Rat} {n : Nat} (hn : n ≠ 0) (h : Whole (u ^ n)) : Whole u := by
  obtain ⟨i, hi⟩ := h
  have : u.den ^ n = 1 := by rw [← Rat.den_pow, hi, Rat.den_intCast]
  exact ⟨u.num, Rat.ext rfl ((Nat.pow_eq_one.mp this).resolve_right hn)⟩

section
variable {n : Nat} {a : Num} {w : Rat}

theorem over_bottom (b : Nat) (a : Num) : (over b a).value * (a.bottom : Rat) = (b : Rat) := by
  cases a with
  | int i => exact Rat.mul_one _
  | part m d =>
    show (Num.make (.ofNat b) (d + 1)).value * ((d + 1 : Nat) : Rat) = _
    rw [Num.make_value _ (Nat.succ_ne_zero d), Rat.mkRat_eq_div,
      Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.succ_pos d)))]
    rfl

theorem over_le {b : Nat} : (over b a).value ≤ w ↔ (b : Rat) ≤ w * (a.bottom : Rat) := by
  rw [← over_bottom b a, ← Rat.not_lt, ← Rat.not_lt, Rat.mul_lt_mul_right a.bottom_pos]

theorem le_over {b : Nat} : w ≤ (over b a).value ↔ w * (a.bottom : Rat) ≤ (b : Rat) := by
  rw [← over_bottom b a, ← Rat.not_lt, ← Rat.not_lt, Rat.mul_lt_mul_right a.bottom_pos]

theorem scaled_eq (hn : n ≠ 0) (h : 0 ≤ a.value) :
    ((scaled n a : Nat) : Rat) = a.value * (a.bottom : Rat) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have top : 0 ≤ a.top := by
    rw [← Rat.intCast_nonneg, ← a.value_bottom]
    exact Rat.mul_nonneg h (Rat.le_of_lt a.bottom_pos)
  rw [scaled, Int.natAbs_k_eq, Nat.succ_eq_add_one, Rat.pow_succ, Rat.mul_comm (_ ^ m),
    ← Rat.mul_assoc, a.value_bottom, ← Int.natAbs_of_nonneg top]
  exact (Rat.natCast_mul _ _).trans (congrArg _ (Rat.natCast_pow _ _))

/-- What is known about `w ^ n` holds for `(w d) ^ n` and `scaled`, where `d` is the denominator. -/
theorem scaled_le (hn : n ≠ 0) (h : 0 ≤ a.value) (k : w ^ n ≤ a.value) :
    (w * (a.bottom : Rat)) ^ n ≤ ((scaled n a : Nat) : Rat) := by
  rw [scaled_eq hn h, mul_pow]
  exact Rat.mul_le_mul_of_nonneg_right k (Rat.pow_nonneg (Rat.le_of_lt a.bottom_pos))

theorem le_scaled (hn : n ≠ 0) (h : 0 ≤ a.value) (k : a.value ≤ w ^ n) :
    ((scaled n a : Nat) : Rat) ≤ (w * (a.bottom : Rat)) ^ n := by
  rw [scaled_eq hn h, mul_pow]
  exact Rat.mul_le_mul_of_nonneg_right k (Rat.pow_nonneg (Rat.le_of_lt a.bottom_pos))

theorem cast_pow (b n : Nat) : ((Nat.pow b n : Nat) : Rat) = (b : Rat) ^ n := Rat.natCast_pow b n

/-- There is no integer between `b` and `b + 1`. -/
theorem no_between {u : Rat} {b : Nat} (h : Whole u) (k : (b : Rat) < u) :
    ((b + 1 : Nat) : Rat) ≤ u := by
  obtain ⟨i, rfl⟩ := h
  exact Rat.intCast_le_intCast.mpr (Rat.intCast_lt_intCast.mp k)

theorem exactRoot_has (hn : n ≠ 0) (hw : 0 ≤ w) (h : w ^ n = a.value) :
    ∃ R, exactRoot n a = some R ∧ R.Has w := by
  have pos : 0 ≤ a.value := h ▸ Rat.pow_nonneg hw
  have eq : (w * (a.bottom : Rat)) ^ n = ((scaled n a : Nat) : Rat) := by
    rw [scaled_eq hn pos, mul_pow, h]
  have hu : 0 ≤ w * (a.bottom : Rat) := Rat.mul_nonneg hw (Rat.le_of_lt a.bottom_pos)
  unfold exactRoot
  rw [natural_eq, natural_eq]
  generalize scaled n a = N at eq
  generalize root n N = b
  have hb : (0 : Rat) ≤ (b : Rat) := Rat.natCast_nonneg
  cases e1 : Nat.beq (Nat.pow b n) N
  · dsimp only
    cases e2 : (if% Nat.ble (Nat.pow b n) N then Nat.blt N (Nat.pow (Nat.succ b) n) else false)
    · exact ⟨_, rfl, .everything⟩
    · exfalso
      have low : b ^ n < N := Nat.lt_of_le_of_ne (Nat.le_of_ble_eq_true (if_and e2).1)
        (Nat.ne_of_beq_eq_false e1)
      have high : N < (b + 1) ^ n := Nat.le_of_ble_eq_true (if_and e2).2
      have low := lt_of_pow hu (n := n) (a := (b : Rat)) (by
        rw [eq, ← cast_pow]; exact Rat.natCast_lt_natCast.mpr low)
      have high := lt_of_pow Rat.natCast_nonneg (n := n) (b := ((b + 1 : Nat) : Rat)) (by
        rw [eq, ← cast_pow]; exact Rat.natCast_lt_natCast.mpr high)
      exact Rat.not_lt.mpr (no_between (whole_of_pow hn ⟨(N : Int), eq⟩) low) high
  · refine ⟨_, rfl, ?_⟩
    have u : w * (a.bottom : Rat) = (b : Rat) :=
      eq_of_pow hn hu hb (by rw [eq, ← cast_pow, Nat.eq_of_beq_eq_true e1])
    have : w = (over b a).value :=
      Rat.le_antisymm (le_over.mpr (same_le u)) (over_le.mpr (same_le u.symm))
    exact this ▸ .point _

theorem rootAbove_le {whole : Bool} (hn : n ≠ 0) (hw : 0 ≤ w)
    (hi : whole = true → Whole w ∧ a.bottom = 1) (h : w ^ n ≤ a.value) {x : Num}
    (e : rootAbove n whole a = some x) : w ≤ x.value := by
  have le := scaled_le hn (Rat.le_trans (Rat.pow_nonneg hw) h) h
  unfold rootAbove at e
  rw [natural_eq, natural_eq] at e
  generalize scaled n a = N at le e
  generalize root n N = b at e
  cases e1 : Nat.ble (Nat.pow (Nat.succ b) n) N <;> rw [e1] at e
  · have high : N < (b + 1) ^ n :=
      Nat.not_le.mp (Nat.not_le_of_not_ble_eq_true (Bool.eq_false_iff.mp e1))
    have high := lt_of_pow Rat.natCast_nonneg (n := n) (b := ((b + 1 : Nat) : Rat))
      (Std.lt_of_le_of_lt le (by rw [← cast_pow]; exact Rat.natCast_lt_natCast.mpr high))
    dsimp only at e
    cases e2 : (if% whole then true else Nat.beq (Nat.pow b n) N) <;> rw [e2] at e <;> cases e
    · exact le_over.mpr (Rat.le_of_lt high)
    · refine le_over.mpr ?_
      cases whole with
      | false =>
        exact le_of_pow hn Rat.natCast_nonneg (by rwa [← cast_pow, Nat.eq_of_beq_eq_true e2])
      | true =>
        obtain ⟨wh, one⟩ := hi rfl
        refine Rat.not_lt.mp fun k => Rat.not_lt.mpr (no_between ?_ k) high
        rw [one]
        exact wh.mul .one
  · nomatch e

theorem rootBelow_le {whole : Bool} (hn : n ≠ 0) (hw : 0 ≤ w)
    (hi : whole = true → Whole w ∧ a.bottom = 1) (ha : 0 ≤ a.value) (h : a.value ≤ w ^ n) {x : Num}
    (e : rootBelow n whole a = some x) : x.value ≤ w := by
  have le := le_scaled hn ha h
  have hu : 0 ≤ w * (a.bottom : Rat) := Rat.mul_nonneg hw (Rat.le_of_lt a.bottom_pos)
  unfold rootBelow at e
  rw [natural_eq, natural_eq] at e
  generalize scaled n a = N at le e
  generalize root n N = b at e
  cases e1 : Nat.ble (Nat.pow b n) N <;> rw [e1] at e
  · nomatch e
  · dsimp only at e
    cases e2 : (if% whole then Nat.blt (Nat.pow b n) N else false) <;> rw [e2] at e <;> cases e
    · refine over_le.mpr (le_of_pow hn hu (Rat.le_trans ?_ le))
      rw [← cast_pow]
      exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true e1)
    · obtain ⟨wh, one⟩ := hi (if_and e2).1
      refine over_le.mpr (no_between (one ▸ wh.mul .one) (lt_of_pow hu (n := n) ?_))
      refine Std.lt_of_lt_of_le ?_ le
      rw [← cast_pow]
      exact Rat.natCast_lt_natCast.mpr (Nat.le_of_ble_eq_true (if_and e2).2)

/-- An end of the powers of integers, rounded up. -/
theorem round_end {whole : Bool} {p : Rat} (hp : whole = true → Whole p) (h : a.value ≤ p) :
    a.value ≤ (if% whole then a.ceil else a : Num).value ∧
      (if% whole then a.ceil else a : Num).value ≤ p ∧
      (whole = true → ∃ i, (if% whole then a.ceil else a : Num) = .int i) := by
  cases whole with
  | false => exact ⟨Rat.le_refl, h, nofun⟩
  | true =>
    obtain ⟨i, rfl⟩ := hp rfl
    exact ⟨a.le_ceil, (a.ceil_value i).mpr h, fun _ => ⟨_, a.ceil_top⟩⟩

theorem roots_has {whole : Bool} {T : Interval} (hn : n ≠ 0) (hw : 0 ≤ w)
    (hi : whole = true → Whole w) (h : T.Has (w ^ n)) :
    ∃ R, roots n whole T = some R ∧ R.Has w := by
  have hp : whole = true → Whole (w ^ n) := fun e => (hi e).pow n
  have pos : 0 ≤ w ^ n := Rat.pow_nonneg hw
  unfold roots
  cases e1 : Nat.beq n 1
  · dsimp only
    cases e2 : T.high.positive
    · dsimp only
      cases e3 : T.pointed with
      | some a => exact exactRoot_has hn hw (h.pointed e3)
      | none =>
        obtain ⟨low, high, tw⟩ := T
        refine ⟨_, rfl, ?_, ?_, nofun⟩
        · dsimp only
          cases e4 : low.positive
          · exact End.below_some hw
          · cases low with
            | none => nomatch e4
            | some a =>
              obtain ⟨h1, h2, h3⟩ := round_end hp h.low.get
              intro x e
              refine rootBelow_le hn hw (fun e => ⟨hi e, ?_⟩)
                (Rat.le_trans (Rat.le_of_lt ?_) h1) h2 e
              · obtain ⟨i, hi⟩ := h3 e
                exact congrArg Num.bottom hi
              · exact (Num.positive_iff a).mp e4
        · cases high with
          | none => exact .none
          | some b =>
            obtain ⟨-, h2, h3⟩ := round_end (fun e => (hp e).neg) h.high.get
            dsimp only
            cases e : rootAbove n whole (if% whole then b.ceil else b : Num).neg with
            | none => exact .none
            | some x =>
              refine End.below_some ?_
              rw [Num.neg_value]
              refine Rat.neg_le_neg (rootAbove_le hn hw (fun e => ⟨hi e, ?_⟩) ?_ e)
              · obtain ⟨i, hi⟩ := h3 e
                exact congrArg (fun a => a.neg.bottom) hi
              · rw [Num.neg_value]
                exact Rat.le_neg_iff.mpr h2
    · exact absurd (h.high.positive e2) (Rat.not_lt.mpr (Rat.neg_le_neg pos))
  · cases Nat.eq_of_beq_eq_true e1
    exact ⟨_, rfl, Rat.pow_one w ▸ h⟩

end

/-! ### Boxes -/

/-- The number that a name has, or 0. -/
def number (y : Env) (n : Nat) : Rat := ((y.lookup n).bind Value.rational).getD 0

namespace Box

/-- The names have numbers in their intervals. -/
def Holds (X : Box) (y : Env) : Prop := ∀ p ∈ X, p.2.Has (number y p.1)

variable {X Y : Box} {y : Env}

theorem Holds.find (h : X.Holds y) (n : Nat) : (X.find n).Has (number y n) := by
  induction X with
  | nil => exact .everything
  | cons p X ih =>
    show Interval.Has (if% Nat.beq p.1 n then p.2 else Box.find X n) _
    cases e : Nat.beq p.1 n
    · exact ih fun q hq => h q (.tail _ hq)
    · exact Nat.eq_of_beq_eq_true e ▸ h p (.head _)

theorem Holds.cut {n : Nat} {T : Interval} (h : X.Holds y) (k : T.Has (number y n)) :
    ∃ Y, X.cut n T = some Y ∧ Y.Holds y := by
  induction X with
  | nil => exact ⟨_, rfl, h⟩
  | cons p X ih =>
    show ∃ Y, (if% Nat.beq p.1 n then (p.2.shrink T).force fun J =>
      if% J.empty then none else some ((p.1, J) :: X)
      else (Box.cut n T X).rec none fun X => some (p :: X)) = some Y ∧ _
    have hp := h p (.head _)
    have hX : Holds X y := fun q hq => h q (.tail _ hq)
    cases e : Nat.beq p.1 n
    · obtain ⟨Y, e, hY⟩ := ih hX
      dsimp only
      rw [e]
      exact ⟨_, rfl, List.forall_mem_cons.mpr ⟨hp, hY⟩⟩
    · cases Nat.eq_of_beq_eq_true e
      have := hp.shrink k
      dsimp only
      rw [Interval.force_eq, this.empty]
      exact ⟨_, rfl, List.forall_mem_cons.mpr ⟨this, hX⟩⟩

/-- The hull of two boxes, entry by entry. -/
theorem zip_holds : (X Y : Box) → X.Holds y ∨ Y.Holds y → Holds (X.zipWith (fun a b =>
    (a.1, if% Nat.beq a.1 b.1 then a.2.join b.2 else .everything)) Y) y
  | [], _, _ => List.forall_mem_nil _
  | _ :: _, [], _ => List.forall_mem_nil _
  | a :: X, b :: Y, h => by
    refine List.forall_mem_cons.mpr ⟨?_, zip_holds X Y ?_⟩
    · dsimp only
      cases e : Nat.beq a.1 b.1
      · exact .everything
      · rcases h with h | h
        · exact (h a (.head _)).join_left _
        · exact (Nat.eq_of_beq_eq_true e ▸ h b (.head _)).join_right _
    · exact h.imp (fun h q hq => h q (.tail _ hq)) fun h q hq => h q (.tail _ hq)

/-- The rows of one of the boxes are in the hull. -/
theorem hull_holds {X Y : Option Box}
    (h : (∃ Z, X = some Z ∧ Z.Holds y) ∨ ∃ Z, Y = some Z ∧ Z.Holds y) :
    ∃ Z, hull X Y = some Z ∧ Z.Holds y := by
  cases X with
  | none => exact h.resolve_left fun ⟨_, e, _⟩ => nomatch e
  | some X =>
    cases Y with
    | none => exact h.resolve_right fun ⟨_, e, _⟩ => nomatch e
    | some Y =>
      refine ⟨_, rfl, zip_holds X Y (h.imp ?_ ?_)⟩ <;> rintro ⟨_, e, h⟩ <;> cases e <;> exact h

end Box

end Bounds

end Problema.General
