import Problema.Bounds
/-!
What a rule says about the names in it, before they have values. The other names are known. An
`Estimate` describes an expression: its value, the numbers that it can have, or what follows if it
is true, false or undefined.
-/

namespace Problema.General.Bounds

/-! ### Expressions -/

/-- What is known about an expression: its value, or that it is a number or a truth value if it has
a value. `void` follows if it has none. -/
inductive Estimate where
  | known (v : Option Value)
  | number (n : Number) (void : Claim)
  | truth (yes no void : Claim)
  | nothing

/-- The names that still wait for a value, those of them that are numbers, and what is known in a
row about those that stand for an expression. -/
structure Gap where
  waiting : List Nat
  numbers : List Nat
  defined : List (Nat × (Env → Estimate))

/-- What is known about an expression while some names wait and the others have values. -/
abbrev Guess := Gap → Env → Estimate

namespace Estimate

/-- A value that is calculated at once. -/
noncomputable def settled (v : Option Value) : Estimate :=
  v.rec (known none) fun v => v.rec (fun i => integer i fun i => known (some (.int i)))
    (fun q => integer q.num fun n => natural q.den fun d => known (some (.ratio (mkRat n d))))
    (fun b => if% b then known (some (.bit true)) else known (some (.bit false)))
    (fun w => known (some (.word w))) (fun m => known (some (.tuple m)))
    fun ms => known (some (.set ms))

/-- Use the estimate of a number. `none` stands for a known expression without a value. -/
noncomputable def withNumber (a : Estimate) (f : Number → Claim → Estimate) : Estimate :=
  a.rec
    (fun v => v.rec (known none) fun v => (Num.of v).rec nothing fun a => f (.constant a) .never)
    f (fun _ _ _ => nothing) nothing

/-- What follows if the expression is true, false or neither. -/
noncomputable def withTruth (a : Estimate) (f : Claim → Claim → Claim → Estimate) : Estimate :=
  a.rec (fun v => v.rec (f .never .never .any) fun v => v.rec (fun _ => f .never .never .any)
      (fun _ => f .never .never .any)
      (fun b => if% b then f .any .never .never else f .never .any .never)
      (fun _ => f .never .never .any) (fun _ => f .never .never .any) fun _ => f .never .never .any)
    (fun _ _ => f .never .never .any) f (f .any .any .any)

/-- What follows if the expression is true. -/
noncomputable def yes (a : Estimate) : Claim :=
  a.rec (fun v => if% General.yes v then .any else .never) (fun _ _ => .never) (fun y _ _ => y) .any

/-- What follows if the expression is not true. -/
noncomputable def other (a : Estimate) : Claim :=
  a.rec (fun v => if% General.yes v then .never else .any) (fun _ _ => .any)
    (fun _ n u => n.or u) .any

noncomputable def arithmetic (f : Number → Number → Number) (a b : Estimate) : Estimate :=
  a.withNumber fun A u => b.withNumber fun B w => number (f A B) (u.or w)

noncomputable def divide (a b : Estimate) : Estimate :=
  a.withNumber fun A u => b.withNumber fun B w => number (A.div B) ((u.or w).or (.zero B))

noncomputable def modulo (a b : Estimate) : Estimate :=
  a.withNumber fun A u => b.withNumber fun B w => number (A.mod B) <|
    .provided (fun X => (A.image X).rec true fun I => (B.image X).rec true fun J =>
      if% I.whole then J.whole else false) ((u.or w).or (.zero B))

noncomputable def order (yes no : Number → Number → Claim) (a b : Estimate) : Estimate :=
  a.withNumber fun A u => b.withNumber fun B w => truth (yes A B) (no A B) (u.or w)

/-- What follows if the first number is at most the second. -/
noncomputable def atMost (a b : Estimate) : Claim :=
  (order (.less false) (fun A B => .less true B A) a b).yes

noncomputable def apply (f : Number → Number) (a : Estimate) : Estimate :=
  a.withNumber fun A u => number (f A) u

/-- `a ^ n` for a number `n`. -/
noncomputable def raised (n : Nat) : Estimate → Estimate :=
  apply (if% Nat.beq n 0 then fun _ => .constant (.int 1)
    else .raise (Nat.beq (Nat.mod n 2) 0) n)

/-- A power whose exponent is known. -/
noncomputable def pow (a b : Estimate) : Estimate :=
  b.rec (fun v => v.rec (known none) fun v => v.rec
      (fun i => i.rec (fun n => raised n a)
        fun n => divide (known (some (.int 1))) (raised (Nat.succ n) a))
      (fun _ => nothing) (fun _ => nothing) (fun _ => nothing) (fun _ => nothing) fun _ => nothing)
    (fun _ _ => nothing) (fun _ _ _ => nothing) nothing

noncomputable def opposite (a : Estimate) : Estimate := a.withTruth fun y n u => truth n y u

noncomputable def both (a b : Estimate) : Estimate :=
  a.withTruth fun y n u => b.withTruth fun y' n' u' => truth (y.and y') (n.or n') (u.or u')

noncomputable def either (a b : Estimate) : Estimate :=
  a.withTruth fun y n u => b.withTruth fun y' n' u' => truth (y.or y') (n.and n') (u.or u')

/-- What is known about `a` if `c` is true as well. -/
noncomputable def given (c : Claim) (a : Estimate) : Estimate :=
  a.rec (fun v => v.rec nothing fun v => (Num.of v).rec
      (v.rec (fun _ => nothing) (fun _ => nothing)
        (fun b => if% b then truth c .never .never else truth .never c .never) (fun _ => nothing)
        (fun _ => nothing) fun _ => nothing)
      fun a => number (.given c (.constant a)) .never)
    (fun A u => number (A.given c) (c.and u)) (fun y n u => truth (c.and y) (c.and n) (c.and u))
    nothing

/-- What is known about one of two expressions, or about no value if `c` holds. -/
noncomputable def union (c : Claim) (a b : Estimate) : Estimate :=
  a.rec (fun _ => nothing)
    (fun A u => b.rec (fun _ => nothing) (fun B w => number (A.union B) (c.or (u.or w)))
      (fun _ _ _ => nothing) nothing)
    (fun y n u => b.rec (fun _ => nothing) (fun _ _ => nothing)
      (fun y' n' u' => truth (y.or y') (n.or n') (c.or (u.or u'))) nothing)
    nothing

noncomputable def select (c a b : Estimate) : Estimate :=
  let mixed := c.withTruth fun y n u => union u (given y a) (given n b)
  c.rec (fun v => v.rec (known none) fun v => v.rec (fun _ => known none) (fun _ => known none)
      (fun c => if% c then a else b) (fun _ => known none) (fun _ => known none)
      fun _ => known none)
    (fun _ _ => mixed) (fun _ _ _ => mixed) mixed

noncomputable def guard (c a : Estimate) : Estimate :=
  let mixed := c.withTruth fun y n u => (given y a).rec (fun _ => nothing)
    (fun A w => number A ((n.or u).or w)) (fun y' n' w => truth y' n' ((n.or u).or w)) nothing
  c.rec (fun v => if% General.yes v then a else known none)
    (fun _ _ => mixed) (fun _ _ _ => mixed) mixed

end Estimate

/-! ### Operators -/

namespace Guess

noncomputable def unary (op : Estimate → Estimate) : List Guess → Option Guess
  | [f] => some fun g r => op (f g r)
  | _ => none

noncomputable def binary (op : Estimate → Estimate → Estimate) : List Guess → Option Guess
  | [f, h] => some fun g r => op (f g r) (h g r)
  | _ => none

noncomputable def chain (op : Estimate → Estimate → Estimate) : List Guess → Option Guess
  | f :: h :: fs => some ((h :: fs).foldl (fun f h g r => op (f g r) (h g r)) f)
  | _ => none

noncomputable def select : List Guess → Option Guess
  | [c, f, h] => some fun g r => (c g r).select (f g r) (h g r)
  | _ => none

end Guess

/-- What is known about the value of an operator, from what is known about its parts. -/
noncomputable def bounders : List (Nat × (List Guess → Option Guess)) := [
  (w!"add", Guess.chain (.arithmetic .add)),
  (w!"mul", Guess.chain (.arithmetic .mul)),
  (w!"sub", Guess.binary (.arithmetic fun A B => A.add B.neg)),
  (w!"div", Guess.binary .divide),
  (w!"mod", Guess.binary .modulo),
  (w!"pow", Guess.binary .pow),
  (w!"min", Guess.binary (.arithmetic .min)),
  (w!"max", Guess.binary (.arithmetic .max)),
  (w!"neg", Guess.unary (.apply .neg)),
  (w!"abs", Guess.unary (.apply (.raise true 1))),
  (w!"floor", Guess.unary (.apply .floor)),
  (w!"eq", Guess.binary (.order .same .differ)),
  (w!"ne", Guess.binary (.order .differ .same)),
  (w!"le", Guess.binary (.order (.less false) fun A B => .less true B A)),
  (w!"lt", Guess.binary (.order (.less true) fun A B => .less false B A)),
  (w!"ge", Guess.binary (.order (fun A B => .less false B A) (.less true))),
  (w!"gt", Guess.binary (.order (fun A B => .less true B A) (.less false))),
  (w!"distinct", fun _ => some fun _ _ => .nothing),
  (w!"not", Guess.unary .opposite),
  (w!"and", Guess.chain .both),
  (w!"or", Guess.chain .either),
  (w!"implies", Guess.binary fun a b => a.opposite.either b),
  (w!"if", Guess.select),
  (w!"when", Guess.binary .guard)]

/-! ### Names, factors and tables -/

noncomputable def member (n : Nat) (ns : List Nat) : Bool :=
  ns.rec false fun m _ rest => if% Nat.beq m n then true else rest

noncomputable def look (n : Nat) (r : Env) : Option Value :=
  r.rec none fun p _ rest => if% Nat.beq p.1 n then some p.2 else rest

/-- What is known about a name from a list. -/
noncomputable def definition (n : Nat) (ds : List (Nat × (Env → Estimate))) (r : Env) : Estimate :=
  ds.rec .nothing fun p _ rest => if% Nat.beq p.1 n then p.2 r else rest

/-- What is known about a name. -/
noncomputable def Guess.name (n : Nat) : Guess := fun g r =>
  if% member n g.numbers then .number (.name n) .never
  else if% member n g.waiting then definition n g.defined r else .known (look n r)

mutual
/-- Whether two expressions are the same. -/
def alike : Data → Data → Bool
  | .word a, .word b => Nat.beq a b
  | .int a, .int b => decide (a = b)
  | .bool a, .bool b => a == b
  | .list a, .list b => allAlike a b
  | _, _ => false
def allAlike : Items → Items → Bool
  | .nil, .nil => true
  | .cons x xs, .cons y ys => alike x y && allAlike xs ys
  | _, _ => false
end

/-- Equal factors side by side are one power: `x * x` is never negative. -/
def powers : List (Data × Guess) → List (Data × Guess × Nat)
  | [] => []
  | (d, f) :: fs =>
    match powers fs with
    | (e, h, n) :: gs => if alike d e then (d, f, n + 1) :: gs else (d, f, 1) :: (e, h, n) :: gs
    | [] => [(d, f, 1)]

/-- The product of some powers. -/
noncomputable def Guess.product : List (Data × Guess × Nat) → Guess
  | [] => fun _ _ => .nothing
  | [(_, f, n)] => fun g r => if% Nat.beq n 1 then f g r else .raised n (f g r)
  | (_, f, n) :: fs =>
    let rest := product fs
    fun g r => .arithmetic .mul (if% Nat.beq n 1 then f g r else .raised n (f g r)) (rest g r)

/-- An interval with all numbers of a column, if it has only numbers. -/
noncomputable def column : List (Option Value) → Option Interval
  | [] => none
  | [v] => (v.bind Num.of).map .point
  | v :: vs => (v.bind Num.of).bind fun a => (column vs).map fun I => (Interval.point a).join I

/-- The intervals of the columns of a table. -/
noncomputable def columns : Nat → List (List Value) → List (Option Interval)
  | 0, _ => []
  | n + 1, rs => column (rs.map List.head?) :: columns n (rs.map List.tail)

/-- Each expression is in the interval of its column. -/
noncomputable def among : List Guess → List (Option Interval) → Gap → Env → Claim
  | f :: fs, I :: Is, g, r =>
    let rest := among fs Is g r
    I.rec rest fun I =>
      (f g r).rec (fun _ => rest) (fun A _ => .and { use := A.narrow I } rest)
      (fun _ _ _ => rest) rest
  | _, _, _, _ => .any

noncomputable def Guess.table (rs : List (List Value)) (fs : List Guess) : Guess :=
  let Is := columns fs.length rs
  fun g r => .truth (among fs Is g r) .any .any

/-! ## All of this is right -/

/-! ### Estimates -/

/-- What is known about an expression is right if it has the value `v` in the row `y`. -/
def Estimate.Sound (e : Estimate) (v : Option Value) (y : Env) : Prop :=
  match e with
  | .known w => v = w
  | .number A u => (∀ x, v = some x → ∃ q, x = .number q ∧ A.Holds y q) ∧ (v = none → u.Holds y)
  | .truth t f u => (v = some (.bit true) → t.Holds y) ∧ (v = some (.bit false) → f.Holds y) ∧
      ((∀ b, v ≠ some (.bit b)) → u.Holds y)
  | .nothing => True

namespace Estimate
variable {a b : Estimate} {v w : Option Value} {y : Env}

theorem number_defined {A : Number} {u : Claim} {q : Rat} (h : A.Holds y q) :
    (number A u).Sound (some (.number q)) y := ⟨fun _ e => ⟨q, (Option.some.inj e).symm, h⟩, nofun⟩

theorem number_undefined {A : Number} {u : Claim} (h : u.Holds y) : (number A u).Sound none y :=
  ⟨nofun, fun _ => h⟩

theorem truth_undefined {t f u : Claim} (h : u.Holds y) : (truth t f u).Sound none y :=
  ⟨nofun, nofun, fun _ => h⟩

theorem number_bit {q : Rat} {b : Bool} : Value.number q ≠ .bit b := by
  unfold Value.number
  split <;> nofun

theorem withNumber_sound {f : Number → Claim → Estimate} (h : a.Sound v y)
    (undefined : ∀ A u, v = none → u.Holds y → (f A u).Sound w y) (void : v = none → w = none)
    (defined : ∀ A u q, v = some (.number q) → A.Holds y q → (f A u).Sound w y) :
    (a.withNumber f).Sound w y := by
  cases a with
  | known x =>
    cases (h : v = x)
    cases v with
    | none => exact void rfl
    | some x =>
      dsimp only [withNumber]
      cases e : Num.of x with
      | none => trivial
      | some a =>
        exact defined _ _ a.value (congrArg some (Num.of_some e)) (Number.constant_holds a)
  | number A u =>
    cases v with
    | none => exact undefined A u rfl (h.2 rfl)
    | some x =>
      obtain ⟨q, rfl, hq⟩ := h.1 x rfl
      exact defined A u q rfl hq
  | truth _ _ _ => trivial
  | nothing => trivial

theorem withTruth_sound {f : Claim → Claim → Claim → Estimate} (h : a.Sound v y)
    (step : ∀ t n u, (truth t n u).Sound v y → (f t n u).Sound w y) :
    (a.withTruth f).Sound w y := by
  have void (h : ∀ b, v ≠ some (.bit b)) : (truth .never .never .any).Sound v y :=
    ⟨fun e => absurd e (h _), fun e => absurd e (h _), fun _ => Claim.any_holds⟩
  cases a with
  | known x =>
    cases (h : v = x)
    cases v with
    | none => exact step _ _ _ (void nofun)
    | some x =>
      cases x with
      | bit b =>
        cases b
        · exact step _ _ _ ⟨nofun, fun _ => Claim.any_holds, fun h => absurd rfl (h _)⟩
        · exact step _ _ _ ⟨fun _ => Claim.any_holds, nofun, fun h => absurd rfl (h _)⟩
      | _ => exact step _ _ _ (void nofun)
  | number A u =>
    refine step _ _ _ (void fun b e => ?_)
    obtain ⟨q, e, -⟩ := h.1 _ e
    exact number_bit e.symm
  | truth t n u => exact step _ _ _ h
  | nothing => exact step _ _ _ ⟨fun _ => Claim.any_holds, fun _ => Claim.any_holds,
      fun _ => Claim.any_holds⟩

theorem yes_holds (h : a.Sound (some (.bit true)) y) : a.yes.Holds y := by
  cases a with
  | known x => cases (h : _ = x); exact Claim.any_holds
  | number A u =>
    obtain ⟨q, e, -⟩ := h.1 _ rfl
    exact absurd e.symm number_bit
  | truth t n u => exact h.1 rfl
  | nothing => exact Claim.any_holds

theorem other_holds (h : a.Sound v y) (k : v ≠ some (.bit true)) : a.other.Holds y := by
  cases a with
  | known x =>
    cases (h : v = x)
    dsimp only [other]
    rw [Bool.eq_false_iff.mpr fun z => k (yes_iff.mp z)]
    exact Claim.any_holds
  | number A u => exact Claim.any_holds
  | truth t n u =>
    by_cases e : v = some (.bit false)
    · exact (h.2.1 e).or_left _
    · exact (h.2.2 fun b => by cases b <;> assumption).or_right _
  | nothing => exact Claim.any_holds

/-- An operation on two numbers. -/
theorem pair_sound {f : Number → Claim → Number → Claim → Estimate}
    {op : Value → Value → Option Value} (h : a.Sound v y) (k : b.Sound w y)
    (undefined : ∀ A u B z, u.Holds y ∨ z.Holds y → (f A u B z).Sound none y)
    (defined : ∀ A u B z p q, A.Holds y p → B.Holds y q →
      (f A u B z).Sound (op (.number p) (.number q)) y) :
    (a.withNumber fun A u => b.withNumber fun B z => f A u B z).Sound (strict op v w) y := by
  refine withNumber_sound h (fun A u e hu => ?_) (by rintro rfl; rfl) fun A u p e hA => ?_
  · subst e
    exact withNumber_sound k (fun B z _ hz => undefined _ _ _ _ (.inr hz)) (fun _ => rfl)
      fun B z _ _ _ => undefined _ _ _ _ (.inl hu)
  · subst e
    refine withNumber_sound k (fun B z e hz => ?_) (by rintro rfl; rfl) fun B z q e hB => ?_ <;>
      subst e
    · exact undefined _ _ _ _ (.inr hz)
    · exact defined _ _ _ _ _ _ hA hB

theorem arithmetic_sound {f : Number → Number → Number} {op : Value → Value → Option Value}
    {exact : Rat → Rat → Rat} (hop : ∀ p q, op (.number p) (.number q) = some (.number (exact p q)))
    (hf : ∀ {A B p q}, A.Holds y p → B.Holds y q → (f A B).Holds y (exact p q))
    (h : a.Sound v y) (k : b.Sound w y) : (arithmetic f a b).Sound (strict op v w) y :=
  pair_sound h k
    (fun _ _ _ _ h => number_undefined (h.elim (·.or_left _) (·.or_right _)))
    fun _ _ _ _ p q hA hB => hop p q ▸ number_defined (hf hA hB)

theorem calculated {whole : Int → Int → Int} {exact : Rat → Rat → Rat}
    (same : ∀ i j : Int, ((whole i j : Int) : Rat) = exact i j) (p q : Rat) :
    calculate whole exact (.number p) (.number q) = some (.number (exact p q)) :=
  calculate_number same (rational_number p) (rational_number q)

theorem divide_sound (h : a.Sound v y) (k : b.Sound w y) :
    (a.divide b).Sound (strict General.divide v w) y := by
  refine pair_sound h k (fun _ _ _ _ h => number_undefined
    (.or_left (h.elim (·.or_left _) (·.or_right _)) _)) fun A u B z p q hA hB => ?_
  unfold General.divide
  rw [rational_number, rational_number]
  by_cases hq : q = 0
  · subst hq
    exact number_undefined ((Claim.zero_holds hB).or_right _)
  · rw [Option.bind_some, Option.bind_some, ite_eq_right hq]
    exact number_defined (Number.div_holds hA hB hq)

theorem number_whole {q : Rat} (h : q.den = 1) : ∃ i : Int, q = i ∧ Value.number q = .int i :=
  ⟨q.num, Rat.ext rfl h, by rw [Value.number, ite_eq_left h]⟩

theorem whole_den {q : Rat} (h : Whole q) : q.den = 1 := by
  obtain ⟨i, rfl⟩ := h
  rfl

theorem modulo_sound (h : a.Sound v y) (k : b.Sound w y) :
    (a.modulo b).Sound (strict General.modulo v w) y := by
  refine pair_sound h k (fun _ _ _ _ h => number_undefined
    (.provided fun _ _ _ => .or_left (h.elim (·.or_left _) (·.or_right _)) _))
    fun A u B z p q hA hB => ?_
  by_cases hw : p.den = 1 ∧ q.den = 1
  · obtain ⟨i, rfl, ei⟩ := number_whole hw.1
    obtain ⟨j, rfl, ej⟩ := number_whole hw.2
    rw [ei, ej]
    show Estimate.Sound _ (if j = 0 then none else some (.int (i % j))) y
    by_cases hj : j = 0
    · subst hj
      exact number_undefined (.provided fun _ _ _ => (Claim.zero_holds hB).or_right _)
    · rw [ite_eq_right hj, ← number_int]
      exact number_defined (Number.mod_holds hj hA hB)
  · have e : General.modulo (.number p) (.number q) = none := by
      unfold General.modulo Value.number
      split
      · next e1 e2 =>
        refine absurd ⟨?_, ?_⟩ hw
        · exact Decidable.byContradiction fun h => by rw [ite_eq_right h] at e1; nomatch e1
        · exact Decidable.byContradiction fun h => by rw [ite_eq_right h] at e2; nomatch e2
      · rfl
    rw [e]
    refine number_undefined (.provided fun X hX t => absurd ?_ hw)
    obtain ⟨I, e1, hI⟩ := hA.image X hX
    obtain ⟨J, e2, hJ⟩ := hB.image X hX
    rw [e1, e2] at t
    exact ⟨whole_den (hI.whole (if_and t).1), whole_den (hJ.whole (if_and t).2)⟩

theorem order_sound {yes no : Number → Number → Claim} {op : Value → Value → Option Value}
    {r : Rat → Rat → Prop} [∀ p q, Decidable (r p q)]
    (hop : ∀ p q, op (.number p) (.number q) = some (.bit (decide (r p q))))
    (hy : ∀ {A B p q}, A.Holds y p → B.Holds y q → r p q → (yes A B).Holds y)
    (hn : ∀ {A B p q}, A.Holds y p → B.Holds y q → ¬ r p q → (no A B).Holds y)
    (h : a.Sound v y) (k : b.Sound w y) : (order yes no a b).Sound (strict op v w) y := by
  refine pair_sound h k
    (fun _ _ _ _ h => truth_undefined (h.elim (·.or_left _) (·.or_right _)))
    fun A u B z p q hA hB => ?_
  rw [hop]
  refine ⟨fun e => hy hA hB ?_, fun e => hn hA hB ?_, fun e => absurd rfl (e _)⟩
  · exact of_decide_eq_true (Value.bit.inj (Option.some.inj e))
  · exact of_decide_eq_false (Value.bit.inj (Option.some.inj e))

theorem compared {whole : Int → Int → Bool} {exact : Rat → Rat → Bool}
    (same : ∀ i j : Int, whole i j = exact i j) (p q : Rat) :
    compare whole exact (.number p) (.number q) = some (.bit (exact p q)) := by
  unfold compare
  split
  · next i j e1 e2 =>
    have h1 := congrArg Value.rational e1
    have h2 := congrArg Value.rational e2
    rw [rational_number] at h1 h2
    cases h1; cases h2
    rw [same]
  · rw [rational_number, rational_number]; rfl

theorem apply_sound {f : Number → Number} {op : Value → Option Value} {g : Rat → Rat}
    (hop : ∀ p, op (.number p) = some (.number (g p)))
    (hf : ∀ {A p}, A.Holds y p → (f A).Holds y (g p)) (h : a.Sound v y) :
    (apply f a).Sound (v.bind op) y :=
  withNumber_sound h (fun _ _ e hu => e ▸ number_undefined hu) (by rintro rfl; rfl)
    fun _ _ q e hA => by rw [e, Option.bind_some, hop]; exact number_defined (hf hA)

theorem negated (p : Rat) : negate (.number p) = some (.number (-p)) := by
  unfold Value.number
  by_cases h : p.den = 1
  · rw [ite_eq_left h, ite_eq_left (show (-p).den = 1 from h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ (-p).den = 1 from h)]; rfl

theorem absolutely (p : Rat) : absolute (.number p) = some (.number p.abs) := by
  by_cases h : p.den = 1
  · obtain ⟨i, rfl, e⟩ := number_whole h
    rw [e, Number.intCast_abs, number_int]; rfl
  · have : ¬ p.abs.den = 1 := by
      rcases Rat.le_total (a := 0) (b := p) with k | k
      · rwa [Rat.abs_of_nonneg k]
      · rwa [Rat.abs_of_nonpos k]
    unfold Value.number
    rw [ite_eq_right h, ite_eq_right this]; rfl

theorem floored (p : Rat) : General.floor (.number p) = some (.number (p.floor : Rat)) := by
  rw [General.floor, rational_number, number_int]; rfl

theorem raised_sound {n : Nat} (h : a.Sound v y) :
    (raised n a).Sound (strict power v (some (.int (.ofNat n)))) y := by
  have op : ∀ p, power (.number p) (.int (.ofNat n)) = some (.number (p ^ n)) := fun p => by
    rw [power, rational_number]; rfl
  have e : strict power v (some (.int (.ofNat n))) = v.bind fun x => power x (.int (.ofNat n)) := by
    cases v <;> rfl
  rw [e]
  refine apply_sound op (fun {A p} hA => ?_) h
  cases z : Nat.beq n 0
  · have hn := Nat.ne_of_beq_eq_false z
    cases e : Nat.beq (Nat.mod n 2) 0
    · refine Number.raise_odd ?_ hA
      have := Nat.ne_of_beq_eq_false e
      change n % 2 ≠ 0 at this
      omega
    · have e : n % 2 = 0 := Nat.eq_of_beq_eq_true e
      exact abs_pow_even p e ▸ Number.raise_even hn (.inr e) hA
  · cases Nat.eq_of_beq_eq_true z
    exact Rat.pow_zero p ▸ Number.constant_holds (.int 1)

theorem pow_ne {p : Rat} (h : p ≠ 0) : ∀ n : Nat, p ^ n ≠ 0
  | 0 => by rw [Rat.pow_zero]; decide
  | n + 1 => by
    rw [Rat.pow_succ]
    exact fun z => (Rat.mul_eq_zero.mp z).elim (pow_ne h n) h

theorem power_neg (x : Value) (n : Nat) : power x (.int (.negSucc n)) =
    strict General.divide (some (.int 1)) (power x (.int (.ofNat (n + 1)))) := by
  rw [power, power]
  cases x.rational with
  | none => rfl
  | some p =>
    show (if p = 0 then none else some (.number (p ^ (n + 1))⁻¹)) =
      General.divide (.int 1) (.number (p ^ (n + 1)))
    rw [General.divide, rational_number]
    show _ = (if p ^ (n + 1) = 0 then none else some (.number (1 / p ^ (n + 1))) : Option Value)
    by_cases hp : p = 0
    · subst hp
      rw [ite_eq_left rfl, ite_eq_left (by rw [Rat.pow_succ, Rat.mul_zero])]
    · rw [ite_eq_right hp, ite_eq_right (pow_ne hp _), Rat.div_def, Rat.one_mul]

theorem pow_sound (h : a.Sound v y) (k : b.Sound w y) : (a.pow b).Sound (strict power v w) y := by
  have none : strict power v none = none := by cases v <;> rfl
  cases b with
  | known x =>
    cases (k : w = x)
    cases w with
    | none => exact none
    | some x =>
      cases x with
      | int i =>
        cases i with
        | ofNat n =>
          exact raised_sound h
        | negSucc n =>
          have := divide_sound (v := some (.int 1)) (a := known (some (.int 1))) rfl
            (raised_sound (n := n + 1) h)
          have e : strict power v (some (.int (.negSucc n))) = strict General.divide (some (.int 1))
              (strict power v (some (.int (.ofNat (n + 1))))) := by
            cases v with
            | none => rfl
            | some x => exact power_neg x n
          exact e ▸ this
      | _ => trivial
  | _ => trivial

/-- A value is true, false or neither. -/
theorem three (v : Option Value) :
    v = some (.bit true) ∨ v = some (.bit false) ∨ ∀ b, v ≠ some (.bit b) := by
  cases v with
  | none => exact .inr (.inr nofun)
  | some x =>
    cases x with
    | bit b => cases b <;> simp
    | _ => exact .inr (.inr nofun)

theorem opposite_sound (h : a.Sound v y) : a.opposite.Sound (v.bind General.opposite) y := by
  refine withTruth_sound h fun t n u h => ?_
  rcases three v with rfl | rfl | k
  · exact ⟨nofun, fun _ => h.1 rfl, fun e => absurd rfl (e _)⟩
  · exact ⟨fun _ => h.2.1 rfl, nofun, fun e => absurd rfl (e _)⟩
  · refine ⟨?_, ?_, fun _ => h.2.2 k⟩ <;> intro e <;> cases v with
    | none => nomatch e
    | some x => cases x with
      | bit b => exact absurd rfl (k b)
      | _ => nomatch e

theorem both_true (h : General.both v w = some (.bit true)) :
    v = some (.bit true) ∧ w = some (.bit true) := by
  unfold General.both at h
  split at h <;> simp_all

theorem both_false (h : General.both v w = some (.bit false)) :
    v = some (.bit false) ∨ w = some (.bit false) := by
  unfold General.both at h
  split at h <;> simp_all

theorem either_true (h : General.either v w = some (.bit true)) :
    v = some (.bit true) ∨ w = some (.bit true) := by
  unfold General.either at h
  split at h <;> simp_all

theorem either_false (h : General.either v w = some (.bit false)) :
    v = some (.bit false) ∧ w = some (.bit false) := by
  unfold General.either at h
  split at h <;> simp_all

/-- One of two values is not a truth value, if there is no result. -/
theorem missing {op : Option Value → Option Value → Option Value}
    (bits : ∀ b c, ∃ d, op (some (.bit b)) (some (.bit c)) = some (.bit d))
    (h : ∀ b, op v w ≠ some (.bit b)) :
    (∀ b, v ≠ some (.bit b)) ∨ ∀ b, w ≠ some (.bit b) := by
  rcases Classical.em (∃ b, v = some (.bit b)) with ⟨b, rfl⟩ | hv
  · refine .inr fun c e => ?_
    obtain ⟨d, hd⟩ := bits b c
    exact h d (e ▸ hd)
  · exact .inl fun b e => hv ⟨b, e⟩

theorem both_sound (h : a.Sound v y) (k : b.Sound w y) : (a.both b).Sound (General.both v w) y :=
  withTruth_sound h fun t n u h => withTruth_sound k fun t' n' u' k =>
    ⟨fun e => (h.1 (both_true e).1).and (k.1 (both_true e).2),
     fun e => (both_false e).elim (fun e => (h.2.1 e).or_left _) fun e => (k.2.1 e).or_right _,
     fun e => (missing (fun b c => by cases b <;> exact ⟨_, rfl⟩) e).elim
      (fun e => (h.2.2 e).or_left _) fun e => (k.2.2 e).or_right _⟩

theorem either_sound (h : a.Sound v y) (k : b.Sound w y) :
    (a.either b).Sound (General.either v w) y :=
  withTruth_sound h fun t n u h => withTruth_sound k fun t' n' u' k =>
    ⟨fun e => (either_true e).elim (fun e => (h.1 e).or_left _) fun e => (k.1 e).or_right _,
     fun e => (h.2.1 (either_false e).1).and (k.2.1 (either_false e).2),
     fun e => (missing (fun b c => by cases b <;> exact ⟨_, rfl⟩) e).elim
      (fun e => (h.2.2 e).or_left _) fun e => (k.2.2 e).or_right _⟩

theorem given_sound {c : Claim} (hc : c.Holds y) (h : a.Sound v y) : (given c a).Sound v y := by
  cases a with
  | known x =>
    cases (h : v = x)
    cases v with
    | none => trivial
    | some x =>
      dsimp only [given]
      cases e : Num.of x with
      | none =>
        cases x with
        | bit b =>
          cases b
          · exact ⟨nofun, fun _ => hc, fun h => absurd rfl (h _)⟩
          · exact ⟨fun _ => hc, nofun, fun h => absurd rfl (h _)⟩
        | _ => trivial
      | some a =>
        rw [Num.of_some e]
        exact number_defined (Number.given_holds hc (Number.constant_holds a))
  | number A u =>
    refine ⟨fun x e => ?_, fun e => hc.and (h.2 e)⟩
    obtain ⟨q, e, hq⟩ := h.1 x e
    exact ⟨q, e, Number.given_holds hc hq⟩
  | truth t n u =>
    exact ⟨fun e => hc.and (h.1 e), fun e => hc.and (h.2.1 e), fun e => hc.and (h.2.2 e)⟩
  | nothing => trivial

theorem union_sound {c : Claim} (h : a.Sound v y ∨ b.Sound v y ∨ v = none ∧ c.Holds y) :
    (union c a b).Sound v y := by
  cases a with
  | number A u =>
    cases b with
    | number B z =>
      constructor
      · intro x e
        rcases h with h | h | h
        · obtain ⟨q, e, hq⟩ := h.1 x e
          exact ⟨q, e, Number.union_holds (.inl hq)⟩
        · obtain ⟨q, e, hq⟩ := h.1 x e
          exact ⟨q, e, Number.union_holds (.inr hq)⟩
        · rw [h.1] at e; nomatch e
      · intro e
        rcases h with h | h | h
        · exact ((h.2 e).or_left _).or_right _
        · exact ((h.2 e).or_right _).or_right _
        · exact h.2.or_left _
    | _ => trivial
  | truth t n u =>
    cases b with
    | truth t' n' u' =>
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
      · rcases h with h | h | h
        · exact (h.1 e).or_left _
        · exact (h.1 e).or_right _
        · rw [h.1] at e; nomatch e
      · rcases h with h | h | h
        · exact (h.2.1 e).or_left _
        · exact (h.2.1 e).or_right _
        · rw [h.1] at e; nomatch e
      · rcases h with h | h | h
        · exact ((h.2.2 e).or_left _).or_right _
        · exact ((h.2.2 e).or_right _).or_right _
        · exact h.2.or_left _
    | _ => trivial
  | _ => trivial

/-- The value of `if`. -/
def chosen (c v w : Option Value) : Option Value :=
  match c with
  | some (.bit true) => v
  | some (.bit false) => w
  | _ => none

theorem chosen_none {c : Option Value} (h : ∀ b, c ≠ some (.bit b)) : chosen c v w = none := by
  unfold chosen
  split
  · exact absurd rfl (h _)
  · exact absurd rfl (h _)
  · rfl

theorem select_sound {c : Estimate} {x : Option Value} (hc : c.Sound x y) (h : a.Sound v y)
    (k : b.Sound w y) : (c.select a b).Sound (chosen x v w) y := by
  have mixed : (c.withTruth fun t n u => union u (given t a) (given n b)).Sound (chosen x v w) y :=
    withTruth_sound hc fun t n u hc => by
      rcases three x with rfl | rfl | e
      · exact union_sound (.inl (given_sound (hc.1 rfl) h))
      · exact union_sound (.inr (.inl (given_sound (hc.2.1 rfl) k)))
      · exact union_sound (.inr (.inr ⟨chosen_none e, hc.2.2 e⟩))
  cases c with
  | known z =>
    cases (hc : x = z)
    cases x with
    | none => rfl
    | some z => cases z with
      | bit c => cases c <;> assumption
      | _ => rfl
  | _ => exact mixed

theorem guard_sound {c : Estimate} {x : Option Value} (hc : c.Sound x y) (h : a.Sound v y) :
    (c.guard a).Sound (if x = some (.bit true) then v else none) y := by
  have mixed : (c.withTruth fun t n u => (given t a).rec (fun _ => nothing)
      (fun A w => number A ((n.or u).or w)) (fun t' n' w => truth t' n' ((n.or u).or w))
      nothing).Sound (if x = some (.bit true) then v else none) y :=
    withTruth_sound hc fun t n u hc => by
      have void (hx : x ≠ some (.bit true)) : (n.or u).Holds y := by
        rcases three x with e | e | e
        · exact absurd e hx
        · exact (hc.2.1 e).or_left _
        · exact (hc.2.2 e).or_right _
      by_cases hx : x = some (.bit true)
      · rw [ite_eq_left hx]
        have := given_sound (hc.1 hx) h
        cases e : given t a with
        | known _ => trivial
        | number A w =>
          rw [e] at this
          exact ⟨this.1, fun e => (this.2 e).or_right _⟩
        | truth _ _ _ =>
          rw [e] at this
          exact ⟨this.1, this.2.1, fun e => (this.2.2 e).or_right _⟩
        | nothing => trivial
      · rw [ite_eq_right hx]
        cases given t a with
        | known _ => trivial
        | number A w => exact number_undefined ((void hx).or_left _)
        | truth _ _ _ => exact truth_undefined ((void hx).or_left _)
        | nothing => trivial
  cases c with
  | known z =>
    cases (hc : x = z)
    dsimp only [Estimate.guard]
    cases e : General.yes x
    · rw [ite_eq_right fun z => by rw [yes_iff.mpr z] at e; nomatch e]
      rfl
    · rw [ite_eq_left (yes_iff.mp e)]
      exact h
  | _ => exact mixed

end Estimate

/-- A row gives values to the names that wait. Those that are numbers get a number. -/
structure Completes (g : Gap) (r y : Env) : Prop where
  same : ∀ n, n ∉ g.waiting → y.lookup n = r.lookup n
  numbers : ∀ n ∈ g.numbers, ∃ q, y.lookup n = some (.number q)
  defined : ∀ p ∈ g.defined, (p.2 r).Sound (y.lookup p.1) y

namespace Guess

/-- What is known about an expression is right in every row that completes the present one. -/
def Sound (G : Guess) (f : Fun) : Prop := ∀ g r y, Completes g r y → (G g r).Sound (f y) y

/-- The same for each of several expressions. -/
def All : List Guess → List Fun → Prop
  | [], [] => True
  | G :: Gs, f :: fs => G.Sound f ∧ All Gs fs
  | _, _ => False

/-- What is known about an operator is right if this is so for its parts. -/
def Fits (B : List Guess → Option Guess) (op : List Fun → Option Fun) : Prop :=
  ∀ Gs fs G f, All Gs fs → B Gs = some G → op fs = some f → G.Sound f

theorem unary_fits {E : Estimate → Estimate} {op : Value → Option Value}
    (h : ∀ {a v y}, a.Sound v y → (E a).Sound (v.bind op) y) :
    Fits (unary E) (General.unary op) := by
  intro Gs fs G f all hG hf
  match Gs, fs, all with
  | [a], [f], all =>
    cases hG; cases hf
    exact fun g r y c => h (all.1 g r y c)
  | [], _, _ => nomatch hG
  | _ :: _ :: _, _, _ => nomatch hG

theorem binary_fits {E : Estimate → Estimate → Estimate}
    {op : Option Value → Option Value → Option Value}
    (h : ∀ {a b v w y}, a.Sound v y → b.Sound w y → (E a b).Sound (op v w) y) :
    Fits (binary E) (General.binary op) := by
  intro Gs fs G f all hG hf
  match Gs, fs, all with
  | [a, b], [f, k], all =>
    cases hG; cases hf
    exact fun g r y c => h (all.1 g r y c) (all.2.1 g r y c)
  | [], _, _ => nomatch hG
  | [_], _, _ => nomatch hG
  | _ :: _ :: _ :: _, _, _ => nomatch hG

theorem fold_sound {E : Estimate → Estimate → Estimate}
    {op : Option Value → Option Value → Option Value}
    (h : ∀ {a b v w y}, a.Sound v y → b.Sound w y → (E a b).Sound (op v w) y) :
    (Gs : List Guess) → (fs : List Fun) → All Gs fs → {G : Guess} → {f : Fun} → G.Sound f →
      Sound (Gs.foldl (fun G K g r => E (G g r) (K g r)) G)
        (fs.foldl (fun f k r => op (f r) (k r)) f)
  | [], [], _, _, _, k => k
  | _ :: Gs, _ :: fs, all, _, _, k =>
    fold_sound h Gs fs all.2 fun g r y c => h (k g r y c) (all.1 g r y c)
  | [], _ :: _, all, _, _, _ => all.elim
  | _ :: _, [], all, _, _, _ => all.elim

theorem chain_fits {E : Estimate → Estimate → Estimate}
    {op : Option Value → Option Value → Option Value}
    (h : ∀ {a b v w y}, a.Sound v y → b.Sound w y → (E a b).Sound (op v w) y) :
    Fits (chain E) (General.chain op) := by
  intro Gs fs G f all hG hf
  match Gs, fs, all with
  | _ :: _ :: _, _ :: _ :: _, all =>
    cases hG; cases hf
    exact fold_sound h _ _ all.2 all.1
  | [], _, _ => nomatch hG
  | [_], _, _ => nomatch hG

theorem select_fits : Fits select General.select := by
  intro Gs fs G f all hG hf
  match Gs, fs, all with
  | [c, a, b], [p, f, k], all =>
    cases hG; cases hf
    intro g r y h
    have := Estimate.select_sound (all.1 g r y h) (all.2.1 g r y h) (all.2.2.1 g r y h)
    unfold Estimate.chosen at this
    exact this
  | [], _, _ => nomatch hG
  | [_], _, _ => nomatch hG
  | [_, _], _, _ => nomatch hG
  | _ :: _ :: _ :: _ :: _, _, _ => nomatch hG

theorem guard_fits : Fits (binary Estimate.guard) General.guard := by
  intro Gs fs G f all hG hf
  match Gs, fs, all with
  | [c, a], [p, f], all =>
    cases hG; cases hf
    exact fun g r y h => Estimate.guard_sound (all.1 g r y h) (all.2.1 g r y h)
  | [], _, _ => nomatch hG
  | [_], _, _ => nomatch hG
  | _ :: _ :: _ :: _, _, _ => nomatch hG

theorem number_equal (p q : Rat) : Value.number p = Value.number q ↔ p = q :=
  ⟨number_inj, congrArg _⟩

theorem at_least {A B : Number} {y : Env} {p q : Rat} (hA : A.Holds y p) (hB : B.Holds y q)
    (h : p ≤ q) : (Claim.less false A B).Holds y := Claim.less_holds hA hB h nofun

theorem above {A B : Number} {y : Env} {p q : Rat} (hA : A.Holds y p) (hB : B.Holds y q)
    (h : p < q) : (Claim.less true A B).Holds y :=
  Claim.less_holds hA hB (Rat.le_of_lt h) fun _ => h

open Estimate Bounds.Number in
theorem bounders_fit {w : Nat} {B} (h : bounders.lookup w = some B) {op}
    (k : operators.lookup w = some op) : Fits B op := by
  obtain ⟨op', k', fits⟩ := lookup_pair (R := Fits) bounders operators rfl (by
    simp only [bounders, operators, List.zip_cons_cons, List.zip_nil_right, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · exact chain_fits <| arithmetic_sound (calculated Rat.intCast_add) add_holds
    · exact chain_fits <| arithmetic_sound (calculated Rat.intCast_mul) mul_holds
    · exact binary_fits <| arithmetic_sound (calculated Rat.intCast_sub) fun {_ _ p q} hA hB => by
        show Number.Holds _ _ (p - q)
        exact Rat.sub_eq_add_neg p q ▸ add_holds hA hB.neg
    · exact binary_fits divide_sound
    · exact binary_fits modulo_sound
    · exact binary_fits pow_sound
    · exact binary_fits <| arithmetic_sound (calculated cast_min) min_holds
    · exact binary_fits <| arithmetic_sound (calculated cast_max) max_holds
    · exact unary_fits <| apply_sound negated Holds.neg
    · exact unary_fits <| apply_sound absolutely fun {_ p} hA =>
        Rat.pow_one p.abs ▸ raise_even nofun (.inl rfl) hA
    · exact unary_fits <| apply_sound floored floor_holds
    · exact binary_fits <| order_sound (r := (· = ·))
        (fun p q => congrArg (some <| Value.bit ·) (decide_eq_decide.mpr (number_equal p q)))
        (fun hA hB e => Claim.same_holds hA (e ▸ hB)) Claim.differ_holds
    · exact binary_fits <| order_sound (r := (· ≠ ·))
        (fun p q => congrArg (some <| Value.bit ·) 
          (decide_not.symm.trans (decide_eq_decide.mpr (not_congr (number_equal p q)))))
        Claim.differ_holds fun hA hB e => Claim.same_holds hA (Decidable.of_not_not e ▸ hB)
    · exact binary_fits <| order_sound (r := (· ≤ ·))
        (compared fun _ _ => decide_eq_decide.mpr Rat.intCast_le_intCast.symm)
        at_least fun hA hB e => above hB hA (Rat.not_le.mp e)
    · exact binary_fits <| order_sound (r := (· < ·))
        (compared fun _ _ => decide_eq_decide.mpr Rat.intCast_lt_intCast.symm)
        above fun hA hB e => at_least hB hA (Rat.not_lt.mp e)
    · exact binary_fits <| order_sound (r := fun p q => q ≤ p)
        (compared fun _ _ => decide_eq_decide.mpr Rat.intCast_le_intCast.symm)
        (fun hA hB => at_least hB hA) fun hA hB e => above hA hB (Rat.not_le.mp e)
    · exact binary_fits <| order_sound (r := fun p q => q < p)
        (compared fun _ _ => decide_eq_decide.mpr Rat.intCast_lt_intCast.symm)
        (fun hA hB => above hB hA) fun hA hB e => at_least hA hB (Rat.not_lt.mp e)
    · intro Gs fs G f _ hG _
      cases hG
      exact fun _ _ _ _ => trivial
    · exact unary_fits opposite_sound
    · exact chain_fits both_sound
    · exact chain_fits either_sound
    · exact binary_fits fun h k => either_sound (opposite_sound h) k
    · exact select_fits
    · exact guard_fits) h
  cases k.symm.trans k'
  exact fits

/-! ### Names, products and tables -/

theorem member_iff {n : Nat} : {ns : List Nat} → (member n ns = true ↔ n ∈ ns)
  | [] => ⟨nofun, nofun⟩
  | m :: ns => by
    show (if% Nat.beq m n then true else member n ns) = true ↔ _
    rw [List.mem_cons]
    cases e : Nat.beq m n
    · exact member_iff.trans ⟨.inr, fun h => h.resolve_left fun h => by
        rw [h, Nat.beq_refl] at e; nomatch e⟩
    · exact ⟨fun _ => .inl (Nat.eq_of_beq_eq_true e).symm, fun _ => rfl⟩

theorem look_eq (n : Nat) : (r : Env) → look n r = r.lookup n
  | [] => rfl
  | (m, v) :: r => by
    show (if% Nat.beq m n then some v else look n r) = _
    rw [List.lookup]
    cases e : Nat.beq m n
    · rw [beq_false_of_ne fun h : n = m => by rw [h, Nat.beq_refl] at e; nomatch e]
      exact look_eq n r
    · rw [Nat.eq_of_beq_eq_true e, beq_self_eq_true]

theorem definition_sound {n : Nat} {r y : Env} : {ds : List (Nat × (Env → Estimate))} →
    (∀ p ∈ ds, (p.2 r).Sound (y.lookup p.1) y) → (definition n ds r).Sound (y.lookup n) y
  | [], _ => trivial
  | p :: ds, h => by
    show Estimate.Sound (if% Nat.beq p.1 n then p.2 r else definition n ds r) _ _
    cases e : Nat.beq p.1 n
    · exact definition_sound fun q m => h q (.tail _ m)
    · exact Nat.eq_of_beq_eq_true e ▸ h p (.head _)

theorem name_sound (n : Nat) : (name n).Sound fun r => r.lookup n := fun g r y h => by
  unfold name
  cases e1 : member n g.numbers
  · cases e2 : member n g.waiting
    · exact (h.same n fun m => by rw [member_iff.mpr m] at e2; nomatch e2).trans (look_eq n r).symm
    · exact definition_sound h.defined
  · obtain ⟨q, hq⟩ := h.numbers n (member_iff.mp e1)
    have : number y n = q := by rw [number, hq, Option.bind_some, rational_number]; rfl
    dsimp only
    rw [hq]
    exact Estimate.number_defined (this ▸ Number.name_holds n)

/-- The product of two values. -/
abbrev times : Option Value → Option Value → Option Value :=
  strict (calculate Int.mul Rat.mul)

theorem times_eq (v w : Option Value) : times v w =
    (v.bind Value.rational).bind fun p => (w.bind Value.rational).map fun q => .number (p * q) := by
  cases v with
  | none => rfl
  | some a =>
    cases w with
    | none => cases h : a.rational <;> simp [times, strict, h]
    | some b =>
      show calculate _ _ a b = (a.rational.bind fun p => b.rational.map _)
      cases ha : a.rational with
      | none => exact calculate_none ha
      | some p =>
        cases hb : b.rational with
        | none =>
          unfold calculate
          split
          · contradiction
          · rw [ha, hb]; rfl
        | some q => exact calculate_number Rat.intCast_mul ha hb

theorem times_rational (v w : Option Value) : (times v w).bind Value.rational =
    (v.bind Value.rational).bind fun p => (w.bind Value.rational).map fun q => p * q := by
  rw [times_eq]
  cases v.bind Value.rational <;> cases w.bind Value.rational <;>
    simp [rational_number]

theorem times_assoc (u v w : Option Value) : times (times u v) w = times u (times v w) := by
  rw [times_eq, times_rational, times_eq u, times_rational]
  cases u.bind Value.rational <;> cases v.bind Value.rational <;> cases w.bind Value.rational <;>
    simp [Rat.mul_assoc]

/-- The product of a list of values that is not empty. -/
def multiply : List (Option Value) → Option Value
  | [] => none
  | [v] => v
  | v :: vs => times v (multiply vs)

theorem fold_times : (vs : List (Option Value)) → (v w : Option Value) →
    vs.foldl times (times v w) = times v (vs.foldl times w)
  | [], _, _ => rfl
  | u :: vs, v, w => by rw [List.foldl_cons, List.foldl_cons, times_assoc, fold_times vs]

theorem fold_multiply : (vs : List (Option Value)) → (v : Option Value) →
    vs.foldl times v = multiply (v :: vs)
  | [], _ => rfl
  | w :: vs, v => by rw [List.foldl_cons, fold_times, fold_multiply vs]; rfl

/-- A power as it stands in a product. -/
def raise (v : Option Value) (n : Nat) : Option Value :=
  if n = 1 then v else strict power v (some (.int (.ofNat n)))

theorem power_eq (a : Value) (n : Nat) :
    power a (.int (.ofNat n)) = a.rational.map fun p => .number (p ^ n) := by rw [power]

theorem times_raise (v : Option Value) {n : Nat} (hn : n ≠ 0) :
    times v (raise v n) = raise v (n + 1) := by
  have right : raise v (n + 1) = v.bind fun a => a.rational.map fun p => .number (p ^ (n + 1)) := by
    rw [raise, ite_eq_right fun h => hn (Nat.succ.inj h)]
    cases v with
    | none => rfl
    | some a => exact power_eq a _
  have left : (raise v n).bind Value.rational = (v.bind Value.rational).map fun p => p ^ n := by
    rw [raise]
    split
    · next h => subst h; cases v.bind Value.rational <;> simp [Rat.pow_one]
    · cases v with
      | none => rfl
      | some a =>
        show (power a (.int (.ofNat n))).bind _ = _
        rw [power_eq, Option.bind_some]
        cases a.rational with
        | none => rfl
        | some p => exact rational_number _
  rw [times_eq, left, right]
  cases v with
  | none => rfl
  | some a => cases h : a.rational <;> simp [h, Rat.pow_succ, Rat.mul_comm]

mutual
theorem alike_eq : (d e : Data) → alike d e = true → d = e
  | .word a, .word b, h => congrArg _ (Nat.eq_of_beq_eq_true h)
  | .int a, .int b, h => congrArg _ (of_decide_eq_true h)
  | .bool a, .bool b, h => congrArg _ (eq_of_beq h)
  | .list a, .list b, h => congrArg _ (all_alike_eq a b h)
  | .object _, _, h => by simp [alike] at h
  | .word _, .int _, h | .word _, .bool _, h | .word _, .list _, h | .word _, .object _, h =>
    nomatch h
  | .int _, .word _, h | .int _, .bool _, h | .int _, .list _, h | .int _, .object _, h => nomatch h
  | .bool _, .int _, h | .bool _, .word _, h | .bool _, .list _, h | .bool _, .object _, h =>
    nomatch h
  | .list _, .int _, h | .list _, .bool _, h | .list _, .word _, h | .list _, .object _, h =>
    nomatch h
theorem all_alike_eq : (xs ys : Items) → allAlike xs ys = true → xs = ys
  | .nil, .nil, _ => rfl
  | .cons x xs, .cons y ys, h => by
    obtain ⟨h, k⟩ := Bool.and_eq_true_iff.mp h
    rw [alike_eq x y h, all_alike_eq xs ys k]
  | .nil, .cons _ _, h => nomatch h
  | .cons _ _, .nil, h => nomatch h
end

/-- The value of a list of powers. -/
def weigh (value : Data → Option Value) (l : List (Data × Guess × Nat)) : Option Value :=
  multiply (l.map fun p => raise (value p.1) p.2.2)

theorem multiply_pair (u v : Option Value) (vs : List (Option Value)) :
    times u (multiply (v :: vs)) = multiply (times u v :: vs) := by
  cases vs with
  | nil => rfl
  | cons w vs => exact (times_assoc u v _).symm

theorem powers_spec (value : Data → Option Value) : (l : List (Data × Guess)) →
    weigh value (powers l) = multiply (l.map fun p => value p.1) ∧ (powers l = [] → l = []) ∧
      ∀ p ∈ powers l, p.2.2 ≠ 0 ∧ (p.1, p.2.1) ∈ l
  | [] => ⟨rfl, fun _ => rfl, nofun⟩
  | (d, f) :: l => by
    obtain ⟨h1, h2, h3⟩ := powers_spec value l
    rw [powers]
    cases e : powers l with
    | nil =>
      cases h2 e
      exact ⟨by simp [weigh, raise], nofun, by simp⟩
    | cons p gs =>
      obtain ⟨c, k, n⟩ := p
      rw [e] at h1 h3
      obtain ⟨⟨hn, hc⟩, h3⟩ := List.forall_mem_cons.mp h3
      have rest : ∀ p ∈ gs, p.2.2 ≠ 0 ∧ (p.1, p.2.1) ∈ (d, f) :: l :=
        fun p hp => ⟨(h3 p hp).1, .tail _ (h3 p hp).2⟩
      have step : multiply (value d :: l.map fun p => value p.1) =
          times (value d) (weigh value ((c, k, n) :: gs)) := by
        rw [h1]
        cases l with
        | nil => nomatch hc
        | cons q l => rfl
      dsimp only
      split
      · next h =>
        cases alike_eq d c h
        refine ⟨?_, nofun, List.forall_mem_cons.mpr ⟨⟨Nat.succ_ne_zero n, .head _⟩, rest⟩⟩
        rw [List.map_cons, step]
        refine Eq.trans ?_ (multiply_pair _ _ _).symm
        show _ = multiply (times (value d) (raise (value d) n) :: _)
        rw [times_raise _ hn]
        rfl
      · refine ⟨?_, nofun, List.forall_mem_cons.mpr ⟨⟨nofun, .head _⟩,
          List.forall_mem_cons.mpr ⟨⟨hn, .tail _ hc⟩, rest⟩⟩⟩
        rw [List.map_cons, step]
        rfl

theorem product_sound (value : Data → Option Value) {g : Gap} {r y : Env} :
    (l : List (Data × Guess × Nat)) → l ≠ [] →
    (∀ p ∈ l, p.2.2 ≠ 0 ∧ (p.2.1 g r).Sound (value p.1) y) →
    (product l g r).Sound (weigh value l) y
  | [], h, _ => absurd rfl h
  | (d, f, n) :: l, _, h => by
    obtain ⟨⟨hn, hf⟩, h⟩ := List.forall_mem_cons.mp h
    have one : Estimate.Sound (if% Nat.beq n 1 then f g r else .raised n (f g r))
        (raise (value d) n) y := by
      unfold raise
      cases e : Nat.beq n 1
      · rw [ite_eq_right (Nat.ne_of_beq_eq_false e)]
        exact Estimate.raised_sound hf
      · rw [ite_eq_left (Nat.eq_of_beq_eq_true e)]
        exact hf
    cases l with
    | nil => exact one
    | cons p l =>
      exact Estimate.arithmetic_sound (Estimate.calculated Rat.intCast_mul) Number.mul_holds one
        (product_sound value (p :: l) nofun h)

/-- All numbers of a column are in its interval. -/
theorem column_has : (l : List (Option Value)) → {I : Interval} → column l = some I →
    ∀ v ∈ l, ∃ q, v = some (.number q) ∧ I.Has q
  | [v], I, h, w, hw => by
    cases List.mem_singleton.mp hw
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨x, rfl, hx⟩ := Option.bind_eq_some_iff.mp ha
    exact ⟨a.value, congrArg some (Num.of_some hx), .point a⟩
  | v :: u :: l, I, h, w, hw => by
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨J, hJ, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨x, rfl, hx⟩ := Option.bind_eq_some_iff.mp ha
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨a.value, congrArg some (Num.of_some hx), (Interval.Has.point a).join_left J⟩
    · obtain ⟨q, e, hq⟩ := column_has _ hJ w hw
      exact ⟨q, e, hq.join_right _⟩

theorem among_holds {g : Gap} {r y : Env} (h : Completes g r y) : (Gs : List Guess) →
    (fs : List Fun) → All Gs fs → (rs : List (List Value)) → ∀ vs ∈ rs, values fs y = some vs →
    (among Gs (columns Gs.length rs) g r).Holds y
  | [], _, _, _, _, _, _ => Claim.any_holds
  | G :: Gs, f :: fs, all, rs, vs, hm, e => by
    obtain ⟨v, hv, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨ws, hw, rfl⟩ := Option.map_eq_some_iff.mp e
    have rest := among_holds h Gs fs all.2 (rs.map List.tail) ws
      (List.mem_map.mpr ⟨_, hm, rfl⟩) hw
    show Claim.Holds (Option.rec (among Gs _ g r) _ (column (rs.map List.head?))) y
    cases c : column (rs.map List.head?) with
    | none => exact rest
    | some I =>
      obtain ⟨q, e, hI⟩ := column_has _ c (some v) (List.mem_map.mpr ⟨_, hm, rfl⟩)
      have sound := all.1 g r y h
      dsimp only
      cases k : G g r with
      | number A u =>
        rw [k] at sound
        obtain ⟨p, e', hA⟩ := (sound : _ ∧ _).1 _ (hv.trans e)
        cases number_inj e'
        exact Claim.Holds.and (fun X hX => ⟨hA.narrow I X hI hX, rfl, nofun⟩) rest
      | _ => exact rest

theorem table_sound {Gs : List Guess} {fs : List Fun} (all : All Gs fs) (rs : List (List Value)) :
    (table rs Gs).Sound (General.table fs rs) := fun g r y h => by
  refine ⟨fun e => ?_, fun _ => Claim.any_holds, fun _ => Claim.any_holds⟩
  obtain ⟨vs, hv, e⟩ := Option.map_eq_some_iff.mp e
  exact among_holds h Gs fs all rs vs (of_decide_eq_true (Value.bit.inj e)) hv

end Guess

theorem Estimate.settled_eq (v : Option Value) : settled v = known v := by
  cases v with
  | none => rfl
  | some v =>
    cases v with
    | int i => exact integer_eq i fun i => known (some (.int i))
    | ratio q =>
      show integer q.num (fun n => natural q.den fun d => known (some (.ratio (mkRat n d)))) = _
      rw [integer_eq, natural_eq, Rat.mkRat_self]
    | bit b => cases b <;> rfl
    | _ => rfl

end Problema.General.Bounds
