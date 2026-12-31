import Problema.Rationals

namespace Problema.Recurrence

abbrev State := List Rat
abbrev Rows := List (List Rat)

/-- The first coefficient in each row is the constant. Missing coordinates
    in the typed model are zero. The public grammar requires full rows. -/
def dot : List Rat → State → Rat
  | a :: as, x :: xs => a * x + dot as xs
  | _, _ => 0

def step (rows : Rows) (x : State) : State :=
  rows.map fun r => dot r (1 :: x)

/-- Reference trajectory of the simultaneous recurrence. -/
def trajectory (rows : Rows) (x : State) : Nat → State
  | 0 => x
  | n+1 => step rows (trajectory rows x n)

theorem unique (rows : Rows) (x : State) (s : Nat → State)
    (base : s 0 = x) (next : ∀ n, s (n+1) = step rows (s n)) :
    s = trajectory rows x := by
  funext n
  induction n with
  | zero => exact base
  | succ n ih => rw [next,ih,trajectory]

private def axpy (c : Rat) : List Rat → List Rat → List Rat
  | [], ys => ys
  | x :: xs, [] => c*x :: axpy c xs []
  | x :: xs, y :: ys => (c*x + y) :: axpy c xs ys

private theorem dot_axpy (c : Rat) (u v x : List Rat) :
    dot (axpy c u v) x = c * dot u x + dot v x := by
  induction u generalizing v x with
  | nil => simp [axpy,dot,Rat.mul_zero,Rat.zero_add]
  | cons a u ih =>
    cases v <;> cases x <;> simp only [axpy,dot,ih] <;> grind

/-- Substitute a simultaneous update into one affine expression. -/
def combine : List Rat → Rows → List Rat
  | a :: as, r :: rs => axpy a r (combine as rs)
  | _, _ => []

theorem substitution (w : List Rat) (rows : Rows) (x : State) :
    dot (combine w rows) x = dot w (rows.map fun r => dot r x) := by
  induction w generalizing rows with
  | nil => simp [combine,dot]
  | cons a w ih =>
    cases rows <;> simp [combine,dot,dot_axpy,ih]

def compose (outer inner : Rows) : Rows :=
  outer.map fun r => combine r ([1] :: inner)

theorem compose_exact (outer inner : Rows) (x : State) :
    step (compose outer inner) x = step outer (step inner x) := by
  simp [step,compose,Function.comp_def,substitution,dot,Rat.add_zero,Rat.mul_one]

theorem doubled (rows : Rows) (x : State) (n : Nat) :
    trajectory (compose rows rows) x n = trajectory rows x (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [trajectory,ih,compose_exact,Nat.mul_succ,trajectory,trajectory]

private def jumpAux : Nat → Rows → State → Nat → State
  | 0, _, x, _ => x
  | fuel + 1, rows, x, n =>
    if n = 0 then x
    else
      let y := jumpAux fuel (compose rows rows) x (n / 2)
      if n % 2 = 0 then y else step rows y

/-- Binary powering needs one squaring per remaining index bit (structurally recursive, zero `WellFounded.fix`). -/
def jump (rows : Rows) (x : State) (n : Nat) : State :=
  jumpAux (n.log2 + 1) rows x n

private theorem jumpAux_exact (fuel : Nat) (rows : Rows) (x : State) (n : Nat) (h : n < 2 ^ fuel) :
    jumpAux fuel rows x n = trajectory rows x n := by
  induction fuel generalizing rows n with
  | zero =>
    have hn : n = 0 := by omega
    subst hn; rfl
  | succ fuel ih =>
    rw [jumpAux]
    split
    · subst n; rfl
    · have h2 : n / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      simp only [ih (compose rows rows) (n / 2) h2, doubled]
      split
      · rw [show 2 * (n / 2) = n by omega]
      · rw [← trajectory, show (2 * (n / 2)).succ = n by omega]

theorem jump_exact (rows : Rows) (x : State) (n : Nat) :
    jump rows x n = trajectory rows x n :=
  jumpAux_exact (n.log2 + 1) rows x n Nat.lt_log2_self

/-- Closed form of a one-coordinate recurrence, including unit slope. -/
theorem affine (a b x : Rat) (n : Nat) :
    jump [[b,a]] [x] n =
      [if a = 1 then x + (n : Rat)*b else a^n * (x - b/(1-a)) + b/(1-a)] := by
  rw [jump_exact]
  by_cases h : a = 1
  · subst a
    induction n with
    | zero => simp [trajectory,Rat.add_zero]
    | succ n ih =>
      rw [trajectory,ih]
      simp only [step,List.map_cons,List.map_nil,dot,Rat.natCast_add,ite_true]
      grind
  · have nz : 1 - a ≠ 0 := by grind
    have fixed := Rat.div_mul_cancel (a := b) nz
    induction n with
    | zero => simp [trajectory,h]; grind
    | succ n ih =>
      rw [trajectory,ih]
      simp only [step,List.map_cons,List.map_nil,dot,ite_eq_right h,Rat.pow_succ]
      grind

abbrev Column := List (Option Rat)
abbrev Query := Nat × Column

private def collect (xs : Column) : Option State := xs.mapM id

def reading (initial : Column) (rows : List Column) (qs : List Query) : List (Option Rat) :=
  match collect initial, rows.mapM collect with
  | some x, some rs =>
    qs.map fun (n,w) => (collect w).map fun r => dot r (1 :: trajectory rs x n)
  | _, _ => []

def solve (initial : Column) (rows : List Column) (qs : List Query) : List (Option Rat) :=
  match collect initial, rows.mapM collect with
  | some x, some rs =>
    qs.map fun (n,w) => (collect w).map fun r => dot r (1 :: jump rs x n)
  | _, _ => []

theorem exact (initial : Column) (rows : List Column) (qs : List Query) :
    reading initial rows qs = solve initial rows qs := by
  simp only [reading,solve,jump_exact]

end Problema.Recurrence

namespace Problema.Standard.Recurrences

structure Input where
  initial : Recurrence.Column
  rows : List Recurrence.Column
  queries : List Recurrence.Query
  bound : Option Rat

def reference (i : Input) : Spec Rat Rat :=
  Rationals.values (Recurrence.reading i.initial i.rows i.queries) i.bound

def run (i : Input) :=
  Rationals.solve (Fraction.domain (Recurrence.solve i.initial i.rows i.queries)) i.bound

theorem composable : Composable reference run :=
  certify fun i => Rationals.agree _ _ i.bound (Recurrence.exact i.initial i.rows i.queries)

theorem complete : Complete reference run := composable.1

end Problema.Standard.Recurrences
