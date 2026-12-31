import Problema.Estimate
/-!
A search over names whose domains can have no end. As long as a name has a list of values, it is
chosen first. For the others the rule has to give limits: `tighten` uses all conditions on a box
until it does not get much smaller, `probe` looks for a number from which on the conditions are
impossible. What has no limits stays open, and so does a condition or a list of values that a
calculation cannot settle. The search says so: an entry `none` in its result stands for rows about
which nothing is settled.
-/

namespace Problema.General.Bounds

/-! ### Limits -/

/-- Use all conditions once. -/
noncomputable def sweep (cs : List Claim) : Box → Option Box :=
  cs.rec (motive := fun _ => Box → Option Box) some fun c _ rest X => (c.use X).rec none rest

namespace Interval

/-- How many integers there are in an interval, or 1 if it has only one number. -/
noncomputable def size (I : Interval) : Option Nat :=
  I.low.rec none fun a => I.high.rec none fun b =>
    if% I.whole then some (Int.toNat_k (Int.sub_k 1 (Int.add_k a.ceil.top b.ceil.top)))
    else if% (a.add b).nonneg then some 1 else none

/-- The second interval has an end that the first one has not, or at most three quarters of its
integers. -/
noncomputable def progress (I J : Interval) : Bool :=
  if% I.low.rec (J.low.rec false fun _ => true) fun _ => false then true
  else if% I.high.rec (J.high.rec false fun _ => true) fun _ => false then true
  else I.size.rec false fun m => J.size.rec false fun n => Nat.ble (Nat.mul 4 n) (Nat.mul 3 m)

end Interval

noncomputable def Box.progress (X : Box) : Box → Bool :=
  X.rec (motive := fun _ => Box → Bool) (fun _ => false) fun p _ rest Y =>
    Y.rec false fun q Y _ => if% p.2.progress q.2 then true else rest Y

/-- The name with the fewest values and their number. -/
noncomputable def fewest (X : Box) (ns : List Nat) : Option (Nat × Nat) :=
  ns.rec none fun n _ rest => (X.find n).size.rec rest fun k => natural k fun k =>
    rest.rec (some (k, n)) fun p => if% Nat.ble k p.1 then some (k, n) else some p

/-- Use all conditions up to `k` times, as long as this makes the box much smaller and no name has
only one value left. -/
noncomputable def tighten (cs : List Claim) (ns : List Nat) (k : Nat) : Box → Option Box :=
  k.rec (motive := fun _ => Box → Option Box) some fun _ rest X => (sweep cs X).rec none fun Y =>
    if% X.progress Y then
      if% (fewest Y ns).rec false fun p => Nat.ble p.1 1 then some Y else rest Y
    else some Y

def rounds : Nat := 4

/-- The numbers `q ≥ t`, or `-q ≥ t`. -/
noncomputable def beyond (up : Bool) (t : Int) : Interval :=
  if% up then ⟨some (.int t), none, false⟩ else ⟨none, some (.int t), false⟩

/-- The other integers. -/
noncomputable def before (up : Bool) (t : Int) : Interval :=
  if% up then ⟨none, some (.int (Int.sub_k 1 t)), false⟩
  else ⟨some (.int (Int.sub_k 1 t)), none, false⟩

/-- What all claims are about: the conditions, the names without a list of values, and those of
them that are integers. -/
structure Search where
  claims : List Claim
  names : List Nat
  integers : List Nat

namespace Search
variable (s : Search)

noncomputable def squeeze (X : Box) : Option Box := tighten s.claims s.names rounds X

/-- The conditions are impossible in a box. -/
noncomputable def fails (X : Option Box) : Bool :=
  (X.rec none (tighten s.claims [] rounds) : Option Box).rec true fun Y =>
    s.claims.rec false fun c _ rest => if% c.clash Y then true else rest

/-- The conditions are impossible if the name `n` has a value beyond `t`. -/
noncomputable def out (X : Box) (n : Nat) (up : Bool) (t : Int) : Bool :=
  s.fails (X.cut n (beyond up t))

end Search

/-- Halve `w`, as long as nothing is possible from the half on. -/
noncomputable def halve (out : Nat → Bool) (k : Nat) : Nat → Nat :=
  k.rec (motive := fun _ => Nat → Nat) (fun w => w) fun _ rest w =>
    natural (Nat.div w 2) fun h => if% out h then rest h else w

/-- Double `w` until nothing is possible from there on, up to `k` times. -/
noncomputable def climb (out : Nat → Bool) (k : Nat) : Nat → Nat :=
  k.rec (motive := fun _ => Nat → Nat) (fun w => w) fun _ rest w =>
    if% out w then w else natural (Nat.mul 2 w) rest

/-- So many values of one name are listed at most, on each side of 0. -/
def reach : Nat := 65536

private def onceAcc (acc : List Value) : List Value → List Value
  | [] => acc
  | v :: vs => if acc.contains v then onceAcc acc vs else onceAcc (v :: acc) vs

/-- The same values without repetition (keeping the last occurrence, in O(n²) instead of O(2^n)). -/
def once (vs : List Value) : List Value := onceAcc [] vs.reverse

/-- `k` integers from `a` on. -/
noncomputable def upward (k : Nat) : Int → List Value :=
  k.rec (motive := fun _ => Int → List Value) (fun _ => []) fun _ rest a =>
    .int a :: integer (Int.add_k a 1) rest

/-- The integer at the end of an interval, or 0. -/
noncomputable def End.start (a : End) : Int := a.rec 0 fun a => a.ceil.top

namespace Search
variable (s : Search)

/-- Look for a limit of a name on one side, if it has none there. `a` is the end on the other
side. -/
noncomputable def side (n : Nat) (up : Bool) (a b : End) (X : Box) : Option Box :=
  b.rec (integer a.start fun a =>
    let out (w : Nat) : Bool := s.out X n up (Int.add_k a (.ofNat w))
    if% out reach then natural (climb out 16 1) fun w =>
      if% out w then X.cut n (before up (Int.add_k a (.ofNat w))) else some X
    else some X) fun _ => some X

/-- Look for limits of an integer name on both sides. -/
noncomputable def probe (n : Nat) (X : Box) : Option Box :=
  (X.find n).force fun I =>
    if% I.whole then
      (s.side n true I.low I.high X).rec none fun X =>
        (X.find n).force fun J => s.side n false J.high J.low X
    else some X

/-- The integers of an interval: the first one and their number. If there are many, the conditions
can exclude those at the far end. -/
noncomputable def range (n : Nat) (up : Bool) (X : Box) : Option (Int × Nat) :=
  (X.find n).low.rec none fun a => (X.find n).high.rec none fun b =>
    integer a.ceil.top fun a => integer b.ceil.top fun b =>
    natural (Int.toNat_k (Int.sub_k 1 (Int.add_k a b))) fun k =>
      if% Nat.ble k 16 then some (a, k)
      else if% Nat.ble k reach then
        integer (if% up then a else b) fun c =>
        let out (w : Nat) : Bool := s.out X n up (Int.add_k c (.ofNat w))
        natural (halve out 16 k) fun w =>
          if% out w then some (if% up then a else Int.sub_k 1 (Int.add_k c (.ofNat w)), w)
          else some (a, k)
      else none

/-- What `f` finds where the name is at least `t`, or at most `-t`. If this is impossible, it is
`none`. -/
noncomputable def half {α : Type} (X : Box) (n : Nat) (up : Bool) (t : Int) (none : α)
    (f : Box → Option α) : Option α :=
  ((X.cut n (beyond up t)).rec .none s.squeeze : Option Box).rec (some none) f

/-- The integers below 0 and the others. -/
noncomputable def halves (X : Box) (n : Nat) : Option (List Value) :=
  let part (up : Bool) (t : Int) : Option (Int × Nat) := s.half X n up t (0, 0) fun X =>
    if% (X.find n).whole then s.range n up X else none
  (part false 1).rec none fun a => (part true 0).rec none fun b =>
    if% (if% Nat.beq a.2 0 then true else Int.ble' (Int.add_k a.1 (.ofNat a.2)) b.1) then
      some (upward a.2 a.1 ++ upward b.2 b.1)
    else none

/-- The only value of a name. -/
noncomputable def single (X : Box) (n : Nat) : Option (List Value) :=
  (X.find n).pointed.rec none fun a => some [a.written]

/-- The only value of a name on each side of 0. -/
noncomputable def sides (X : Box) (n : Nat) : Option (List Value) :=
  let part (up : Bool) : Option (List Value) := s.half X n up 0 [] fun X => single X n
  (part false).rec none fun a => (part true).rec none fun b => some (once (a ++ b))

/-- The values that an equation leaves for a name. -/
noncomputable def solved (X : Box) (n : Nat) : Option (List Value) :=
  let qs : Option (List Rat) := s.claims.rec none fun c _ rest => (c.roots X n).rec rest some
  qs.map fun qs => once (qs.map Value.number)

/-- The values of a name, if it has limits. -/
noncomputable def list (X : Box) (n : Nat) : Option (List Value) :=
  let I := X.find n
  let segment (p : Int × Nat) : List Value := upward p.2 p.1
  if% I.whole then
    I.size.rec none fun k =>
      if% Nat.ble k 4 then some (upward k I.low.start)
      else if% I.low.nonneg then (s.range n true X).map segment
      else if% I.high.positive then (s.range n false X).map segment
      else s.halves X n
  else if% member n s.integers then none
  else (single X n).rec ((s.sides X n).rec (s.solved X n) some) some

end Search

/-- What the conditions say about the names without a list of values: there is no solution, one of
the names has only these values, or neither. -/
inductive Limit where
  | never
  | among (n : Nat) (vs : List Value) (X : Box)
  | open

namespace Search
variable (s : Search)

/-- The first name with a list of values. -/
noncomputable def first (X : Box) (ns : List Nat) : Limit :=
  ns.rec .open fun n _ rest => (s.list X n).rec rest fun vs => .among n vs X

/-- Leave out the least value of a name, or the greatest one, if the conditions are impossible
there. The result is `none` if they are not. -/
noncomputable def shave (X : Box) (n : Nat) (up : Bool) : Option (Option Box) :=
  if% (X.find n).whole then
    (if% up then (X.find n).high else (X.find n).low).rec none fun a => integer a.ceil.top fun t =>
      if% s.fails (X.cut n (before (Bool.not up) (Int.add_k t 1))) then
        some (X.cut n (beyond (Bool.not up) (Int.add_k t 1)))
      else none
  else none

/-- The first end that can be left out. -/
noncomputable def shaved (X : Box) (ns : List Nat) : Option (Option Box) :=
  ns.rec none fun n _ rest => (s.shave X n false).rec ((s.shave X n true).rec rest some) some

/-- Look for limits of several names. -/
noncomputable def probes (ns : List Nat) : Box → Option Box :=
  ns.rec (motive := fun _ => Box → Option Box) some fun n _ rest X => (s.probe n X).rec none rest

/-- The values of the name with the fewest ones, if there are limits for one. -/
noncomputable def pick (X : Box) (other : Limit) : Limit :=
  (fewest X s.names).rec other fun p => (s.list X p.2).rec other fun vs => .among p.2 vs X

/-- Look for limits, then for ends that can be left out, up to `k` times. -/
noncomputable def limit (k : Nat) : Box → Limit :=
  k.rec (motive := fun _ => Box → Limit) (fun _ => .open) fun _ again X =>
    (s.squeeze X).rec .never fun X => s.pick X <| (s.probes s.names X).rec .never fun X =>
      s.pick X <| (s.shaved X s.names).rec (s.first X s.names) fun X => X.rec .never again

end Search

/-! ### The search -/

/-- A name and its domain. `values` are those in a row, if the domain has an end; they can be
unsettled there. If the values are numbers, `start` is an interval for them. `claim` is what else
the domain says about them. If the name stands for an expression, `guess` is what is known about
it. -/
structure Item where
  name : Nat
  names : List Nat
  values : Option (Env → Option (List Value))
  start : Option Interval
  claim : Option (Gap → Env → Claim)
  guess : Option Guess

/-- The values are integers. -/
noncomputable def Item.integral (i : Item) : Bool := i.start.rec false Interval.whole

/-- A condition: the names on which it depends, whether it is true in a row, if this is settled,
and what follows from it. -/
structure Clause where
  names : List Nat
  holds : Env → Option Bool
  claim : Gap → Env → Claim

/-- Whether all conditions are true. One that is false settles it. -/
noncomputable def judge (ps : List Clause) (r : Env) : Option Bool :=
  ps.rec (some true) fun p _ rest =>
    (p.holds r).rec (rest.rec none fun b => if% b then none else some false) fun b =>
      if% b then rest else some false

/-- The rows that were found, as far as the conditions before them are settled. -/
noncomputable def after (b : Option Bool) (l : List (Option Env)) : List (Option Env) :=
  b.rec (l.rec [] fun _ _ _ => [none]) fun b => if% b then l else []

/-- Calculate a value, then go on. -/
noncomputable def forced {α : Type} (v : Value) (f : Value → α) : α :=
  v.rec (fun i => integer i fun i => f (.int i))
    (fun q => integer q.num fun n => natural q.den fun d => f (.ratio (mkRat n d)))
    (fun b => f (.bit b)) (fun w => f (.word w)) (fun m => f (.tuple m)) fun ms => f (.set ms)

/-- The names with a list of values that depends on none of the names in `ws`. -/
noncomputable def listed (ws : List Nat) (is : List Item) :
    List (Nat × (Env → Option (List Value))) :=
  is.rec [] fun i _ rest => i.values.rec rest fun vs =>
    if% ready ws i.names then (i.name, vs) :: rest else rest

/-- The first of them whose values are settled in a row. -/
noncomputable def settled (r : Env) (l : List (Nat × (Env → Option (List Value)))) :
    Option (Nat × List Value) :=
  l.rec none fun p _ rest => (p.2 r).rec rest fun vs => some (p.1, vs)

/-- Give the name `m` each of its values, test the conditions that this decides, then `go` on with
the others. Conditions on the newest name come first. -/
noncomputable def extend (go : List Item → List Clause → Box → Env → List (Option Env))
    (is : List Item) (ps : List Clause) (r : Env) (m : Nat) (vs : List Value) (X : Box) :
    List (Option Env) :=
  let rest := is.filter fun j => !Nat.beq j.name m
  let waiting := rest.map Item.name
  let now := ps.filter fun p => ready waiting p.names
  let later := ps.filter fun p => !ready waiting p.names
  let later := later.filter (fun p => p.names.contains m) ++
    later.filter fun p => !p.names.contains m
  let Y := X.filter fun p => !Nat.beq p.1 m
  vs.flatMap fun v => forced v fun v =>
    after (judge now ((m, v) :: r)) (go rest later Y ((m, v) :: r))

/-- The names that wait and what is known about them. An expression can contain other names that
stand for one, so there is one step for each of them. -/
noncomputable def Gap.of (is : List Item) : Gap :=
  (is.filterMap Item.guess).rec
    ⟨is.map Item.name, (is.filter fun i => i.start.isSome).map Item.name, []⟩ fun _ _ g =>
      ⟨g.waiting, g.numbers, is.filterMap fun i => i.guess.map fun f => (i.name, f g)⟩

/-- What is known about the names that wait. -/
noncomputable def Search.of (is : List Item) (ps : List Clause) (r : Env) : Search :=
  let gap := Gap.of is
  ⟨(is.filterMap Item.claim ++ ps.map Clause.claim).map fun c => c gap r,
    (is.filter fun i => i.values.isNone).map Item.name, (is.filter Item.integral).map Item.name⟩

/-- The solutions that extend a row. A name whose values are not settled there waits: the others
can still show that there is none. The number bounds the names. -/
noncomputable def seek : Nat → List Item → List Clause → Box → Env → List (Option Env)
  | 0, _, _, _, _ => [none]
  | _ + 1, [], _, _, r => [some r]
  | k + 1, i :: is, ps, X, r =>
    (settled r (listed ((i :: is).map Item.name) (i :: is))).rec
      (((Search.of (i :: is) ps r).limit 16 X).rec [] (extend (seek k) (i :: is) ps r) [none])
      fun p => extend (seek k) (i :: is) ps r p.1 p.2 X

/-- The solutions, each of them once. A condition that depends on none of the names is tested
first. -/
noncomputable def solve (is : List Item) (ps : List Clause) (r : Env) : List (Option Env) :=
  let names := is.map Item.name
  after (judge (ps.filter fun p => ready names p.names) r) <|
    seek (is.length + 1) is (ps.filter fun p => !ready names p.names)
      (is.filterMap fun i => i.start.map fun I => (i.name, I)) r

/-! ### What was found -/

/-- All rows, if everything is settled. -/
noncomputable def allRows (l : List (Option Env)) : Option (List Env) :=
  if% l.all Option.isSome then some (l.filterMap id) else none

/-- Whether there is a row. -/
noncomputable def anyRow (l : List (Option Env)) : Option Bool :=
  if% l.any Option.isSome then some true else if% l.isEmpty then some false else none

/-! ## All of this is right -/

/-! ### Limits are right -/

theorem sweep_holds {y : Env} : {cs : List Claim} → (∀ c ∈ cs, c.Holds y) → {X : Box} → X.Holds y →
    ∃ Z, sweep cs X = some Z ∧ Z.Holds y
  | [], _, X, hX => ⟨X, rfl, hX⟩
  | c :: cs, h, X, hX => by
    obtain ⟨Z, e, hZ⟩ := (h c (.head _) X hX).1
    show ∃ W, (c.use X).rec none (sweep cs) = some W ∧ _
    rw [e]
    exact sweep_holds (fun d hd => h d (.tail _ hd)) hZ

theorem tighten_holds {y : Env} {cs : List Claim} (h : ∀ c ∈ cs, c.Holds y) (ns : List Nat) :
    (k : Nat) → {X : Box} → X.Holds y → ∃ Z, tighten cs ns k X = some Z ∧ Z.Holds y
  | 0, X, hX => ⟨X, rfl, hX⟩
  | k + 1, X, hX => by
    obtain ⟨Z, e, hZ⟩ := sweep_holds h hX
    show ∃ W, (sweep cs X).rec none (fun Y => if% X.progress Y then
      if% (fewest Y ns).rec false fun p => Nat.ble p.1 1 then some Y else tighten cs ns k Y
      else some Y) = some W ∧ _
    rw [e]
    dsimp only
    cases X.progress Z
    · exact ⟨Z, rfl, hZ⟩
    · cases ((fewest Z ns).rec false fun p => Nat.ble p.1 1 : Bool)
      · exact tighten_holds h ns k hZ
      · exact ⟨Z, rfl, hZ⟩

/-- The numbers beyond `t`. -/
theorem beyond_has {up : Bool} {t : Int} {q : Rat} :
    (beyond up t).Has q ↔ (t : Rat) ≤ if up then q else -q := by
  cases up
  · exact ⟨fun h => h.high.get, fun h => ⟨.none, End.below_some h, nofun⟩⟩
  · exact ⟨fun h => h.low.get, fun h => ⟨End.below_some h, .none, nofun⟩⟩

theorem before_has {up : Bool} {t i : Int} (h : ¬ (beyond up t).Has (i : Rat)) :
    (before up t).Has (i : Rat) := by
  rw [beyond_has] at h
  cases up
  · refine ⟨End.below_some ?_, .none, nofun⟩
    have h : ¬ t ≤ -i := fun k => h (by
      rw [ite_eq_right nofun, ← Rat.intCast_neg]; exact Rat.intCast_le_intCast.mpr k)
    exact Rat.intCast_le_intCast.mpr (by rw [Int.sub_k_eq]; omega)
  · refine ⟨.none, End.below_some ?_, nofun⟩
    have h : ¬ t ≤ i := fun k => h (Rat.intCast_le_intCast.mpr k)
    rw [← Rat.intCast_neg]
    exact Rat.intCast_le_intCast.mpr (by rw [Int.sub_k_eq]; omega)

/-- The integers from `p.1` on, as many as `p.2`. -/
def Within (p : Int × Nat) (i : Int) : Prop := p.1 ≤ i ∧ i < p.1 + p.2

namespace Search
variable {s : Search} {y : Env} {X : Box} {n : Nat}

/-- The row satisfies the conditions. -/
def Fits (s : Search) (y : Env) : Prop := ∀ c ∈ s.claims, c.Holds y

theorem Fits.squeeze (h : s.Fits y) (hX : X.Holds y) : ∃ Z, s.squeeze X = some Z ∧ Z.Holds y :=
  tighten_holds h _ _ hX

theorem Fits.fails (h : s.Fits y) (hX : X.Holds y) : s.fails (some X) = false := by
  obtain ⟨Z, e, hZ⟩ := tighten_holds h [] rounds hX
  unfold Search.fails
  dsimp only
  rw [e]
  dsimp only
  unfold Search.Fits at h
  generalize s.claims = cs at h
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    show (if% c.clash Z then true else _) = false
    rw [(h c (.head _) Z hZ).2.1]
    exact ih fun d hd => h d (.tail _ hd)

theorem Fits.out (h : s.Fits y) (hX : X.Holds y) {up : Bool} {t : Int} (e : s.out X n up t = true) :
    ¬ (beyond up t).Has (number y n) := fun k => by
  obtain ⟨Z, e', hZ⟩ := hX.cut k
  rw [Search.out, e', h.fails hZ] at e
  nomatch e

theorem Fits.side (h : s.Fits y) (hX : X.Holds y) (w : Whole (number y n)) (up : Bool) (a b : End) :
    ∃ Z, s.side n up a b X = some Z ∧ Z.Holds y := by
  unfold Search.side
  cases b with
  | some _ => exact ⟨X, rfl, hX⟩
  | none =>
    dsimp only
    rw [integer_eq]
    cases s.out X n up (Int.add_k a.start (.ofNat reach))
    · exact ⟨X, rfl, hX⟩
    · dsimp only
      rw [natural_eq]
      cases e : s.out X n up (Int.add_k a.start (.ofNat (climb
        (fun w => s.out X n up (Int.add_k a.start (.ofNat w))) 16 1)))
      · exact ⟨X, rfl, hX⟩
      · obtain ⟨i, hi⟩ := w
        exact hX.cut (hi ▸ before_has fun k => h.out hX e (hi ▸ k))

theorem Fits.probe (h : s.Fits y) (hX : X.Holds y) : ∃ Z, s.probe n X = some Z ∧ Z.Holds y := by
  unfold Search.probe
  rw [Interval.force_eq]
  cases w : (X.find n).whole
  · exact ⟨X, rfl, hX⟩
  · have w := (hX.find n).whole w
    obtain ⟨Z, e, hZ⟩ := h.side hX w true (X.find n).low (X.find n).high
    dsimp only
    rw [e]
    dsimp only
    rw [Interval.force_eq]
    exact h.side hZ w false _ _

theorem start_le {a : Num} {i : Int} (h : a.value ≤ i) : a.ceil.top ≤ i := (a.ceil_le i).mpr h

theorem neg_start_le {a : Num} {i : Int} (h : a.value ≤ -(i : Rat)) : a.ceil.top ≤ -i :=
  (a.ceil_le (-i)).mpr (by rwa [Rat.intCast_neg])

theorem Fits.range (h : s.Fits y) (hX : X.Holds y) {i : Int} (hi : number y n = i) {up : Bool}
    {p : Int × Nat} (e : s.range n up X = some p) : Within p i := by
  have hI := hi ▸ hX.find n
  unfold Search.range at e
  cases ha : (X.find n).low with
  | none => rw [ha] at e; nomatch e
  | some a =>
    cases hb : (X.find n).high with
    | none => rw [ha, hb] at e; nomatch e
    | some b =>
      have h1 := start_le (hI.low a ha)
      have h2 := neg_start_le (hI.high b hb)
      rw [ha, hb] at e
      dsimp only at e
      rw [integer_eq, integer_eq, natural_eq, integer_eq, natural_eq, Int.toNat_k_eq, Int.sub_k_eq,
        Int.add_k_eq] at e
      generalize a.ceil.top = c at e h1
      generalize b.ceil.top = d at e h2
      rw [show Int.add c d = c + d from rfl] at e
      have all : Within (c, (1 - (c + d)).toNat) i := ⟨h1, by
        show i < c + ((1 - (c + d)).toNat : Int); omega⟩
      generalize (1 - (c + d)).toNat = m at e all
      cases k : Nat.ble m 16 <;> rw [k] at e
      · cases k : Nat.ble m reach <;> rw [k] at e
        · nomatch e
        · dsimp only at e
          generalize halve _ 16 m = w at e
          cases k : s.out X n up (Int.add_k (if% up then c else d) (.ofNat w)) <;> rw [k] at e
          · cases e; exact all
          · have k := h.out hX k
            rw [hi] at k
            have k := before_has k
            cases up <;> cases e
            · refine ⟨(Rat.intCast_le_intCast.mp k.low.get), ?_⟩
              show i < Int.sub_k 1 (Int.add_k d (.ofNat w)) + (w : Int)
              rw [Int.sub_k_eq, Int.add_k_eq]
              show i < 1 - (d + (w : Int)) + w
              omega
            · refine ⟨h1, ?_⟩
              have k := k.high.get
              rw [← Rat.intCast_neg] at k
              have k : Int.sub_k 1 (Int.add_k c (.ofNat w)) ≤ -i := Rat.intCast_le_intCast.mp k
              rw [Int.sub_k_eq, Int.add_k_eq] at k
              have k : 1 - (c + (w : Int)) ≤ -i := k
              show i < c + (w : Int)
              omega
      · cases e; exact all

theorem Fits.half {α : Type} (h : s.Fits y) (hX : X.Holds y) {up : Bool} {t : Int}
    (k : (t : Rat) ≤ if up then number y n else -number y n) (none : α) (f : Box → Option α) :
    ∃ Z, s.half X n up t none f = f Z ∧ Z.Holds y := by
  obtain ⟨Z, e, hZ⟩ := hX.cut (beyond_has.mpr k)
  obtain ⟨W, e', hW⟩ := h.squeeze hZ
  refine ⟨W, ?_, hW⟩
  unfold Search.half
  rw [e]
  dsimp only
  rw [e']

end Search

/-! ### Lists of values -/

theorem mem_upward : (k : Nat) → (a : Int) → (v : Value) →
    (v ∈ upward k a ↔ ∃ i, v = .int i ∧ Within (a, k) i)
  | 0, a, v => ⟨nofun, fun ⟨i, _, h1, h2⟩ => by
      have h1 : a ≤ i := h1
      have h2 : i < a + 0 := h2
      omega⟩
  | k + 1, a, v => by
    show v ∈ Value.int a :: integer (Int.add_k a 1) (upward k) ↔ _
    rw [integer_eq, List.mem_cons, mem_upward k, Int.add_k_eq]
    constructor
    · rintro (rfl | ⟨i, rfl, h1, h2⟩)
      · exact ⟨a, rfl, Int.le_refl a, by show a < a + ((k + 1 : Nat) : Int); omega⟩
      · have h1 : a + 1 ≤ i := h1
        have h2 : i < a + 1 + (k : Int) := h2
        exact ⟨i, rfl, by show a ≤ i; omega, by show i < a + ((k + 1 : Nat) : Int); omega⟩
    · rintro ⟨i, rfl, h1, h2⟩
      have h1 : a ≤ i := h1
      have h2 : i < a + ((k + 1 : Nat) : Int) := h2
      by_cases e : i = a
      · exact .inl (congrArg _ e)
      · exact .inr ⟨i, rfl, by show a + 1 ≤ i; omega, by show i < a + 1 + (k : Int); omega⟩

theorem upward_once : (k : Nat) → (a : Int) → (upward k a).Nodup
  | 0, _ => .nil
  | k + 1, a => by
    show (Value.int a :: integer (Int.add_k a 1) (upward k)).Nodup
    rw [integer_eq, List.nodup_cons, mem_upward, Int.add_k_eq]
    refine ⟨?_, upward_once k _⟩
    rintro ⟨i, e, h1, -⟩
    cases e
    have h1 : a + 1 ≤ a := h1
    omega

private theorem mem_onceAcc {v : Value} (acc : List Value) :
    {vs : List Value} → (v ∈ onceAcc acc vs ↔ v ∈ acc ∨ v ∈ vs)
  | [] => by simp [onceAcc]
  | w :: vs => by
    rw [onceAcc]
    split
    · next h =>
      have hw : w ∈ acc := by simpa using h
      rw [mem_onceAcc, List.mem_cons]
      exact ⟨fun k => k.elim .inl (fun k => .inr (.inr k)),
        fun k => k.elim .inl (fun k => k.elim (fun e => .inl (e ▸ hw)) .inr)⟩
    · rw [mem_onceAcc, List.mem_cons, List.mem_cons]
      grind

theorem mem_once {v : Value} {vs : List Value} : v ∈ once vs ↔ v ∈ vs := by
  rw [once, mem_onceAcc]
  simp

private theorem nodup_onceAcc {acc : List Value} (h : acc.Nodup) :
    (vs : List Value) → (onceAcc acc vs).Nodup
  | [] => h
  | w :: vs => by
    rw [onceAcc]
    split
    · exact nodup_onceAcc h vs
    · next hn => exact nodup_onceAcc (List.nodup_cons.mpr ⟨by simpa using hn, h⟩) vs

theorem nodup_once (vs : List Value) : (once vs).Nodup :=
  nodup_onceAcc .nil vs.reverse

namespace Search
variable {s : Search} {y : Env} {X : Box} {n : Nat} {vs : List Value}

/-- The value of a name that is a number. -/
def value (y : Env) (n : Nat) : Value := .number (number y n)

theorem halves_some (e : s.halves X n = some vs) : ∃ a b,
    s.half X n false 1 (0, 0) (fun X => if% (X.find n).whole then s.range n false X else none) =
        some a ∧
    s.half X n true 0 (0, 0) (fun X => if% (X.find n).whole then s.range n true X else none) =
        some b ∧
    (a.2 = 0 ∨ a.1 + (a.2 : Int) ≤ b.1) ∧ vs = upward a.2 a.1 ++ upward b.2 b.1 := by
  unfold Search.halves at e
  dsimp only at e
  generalize s.half X n false 1 ((0, 0) : Int × Nat) _ = p at e
  generalize s.half X n true 0 ((0, 0) : Int × Nat) _ = q at e
  cases p with
  | none => nomatch e
  | some a =>
    cases q with
    | none => nomatch e
    | some b =>
      dsimp only at e
      cases k : (if% Nat.beq a.2 0 then true else Int.ble' (Int.add_k a.1 (.ofNat a.2)) b.1) <;>
        rw [k] at e <;> cases e
      refine ⟨a, b, rfl, rfl, ?_, rfl⟩
      cases k' : Nat.beq a.2 0
      · rw [k'] at k
        have k := Int.ble'_eq_true _ _ ▸ k
        rw [Int.add_k_eq] at k
        exact .inr k
      · exact .inl (Nat.eq_of_beq_eq_true k')

theorem Fits.part (h : s.Fits y) (hX : X.Holds y) {i : Int} (hi : number y n = i) {up : Bool}
    {t : Int} {none : Int × Nat} {a : Int × Nat}
    (e : s.half X n up t none (fun X => if% (X.find n).whole then s.range n up X else .none) =
      some a)
    (k : (t : Rat) ≤ if up then number y n else -number y n) : Within a i := by
  obtain ⟨Z, e', hZ⟩ :=
    h.half hX k none (fun X => if% (X.find n).whole then s.range n up X else .none)
  rw [e'] at e
  cases w : (Z.find n).whole <;> rw [w] at e
  · nomatch e
  · exact h.range hZ hi e

theorem Fits.halves (h : s.Fits y) (hX : X.Holds y) {i : Int} (hi : number y n = i)
    (e : s.halves X n = some vs) : value y n ∈ vs := by
  obtain ⟨a, b, ha, hb, -, rfl⟩ := halves_some e
  rw [value, hi, number_int, List.mem_append]
  by_cases k : 0 ≤ i
  · refine .inr ((mem_upward _ _ _).mpr ⟨i, rfl, h.part hX hi hb ?_⟩)
    rw [hi]
    exact Rat.intCast_le_intCast.mpr k
  · refine .inl ((mem_upward _ _ _).mpr ⟨i, rfl, h.part hX hi ha ?_⟩)
    rw [hi, ite_eq_right nofun, ← Rat.intCast_neg]
    exact Rat.intCast_le_intCast.mpr (by omega)

theorem halves_once (e : s.halves X n = some vs) : vs.Nodup ∧ ∀ v ∈ vs, ∃ i, v = .int i := by
  obtain ⟨a, b, -, -, apart, rfl⟩ := halves_some e
  constructor
  · refine List.nodup_append.mpr ⟨upward_once _ _, upward_once _ _, ?_⟩
    rintro v hv w hw rfl
    obtain ⟨i, rfl, h1, h2⟩ := (mem_upward _ _ _).mp hv
    obtain ⟨j, e, h3, -⟩ := (mem_upward _ _ _).mp hw
    cases e
    rcases apart with z | le
    · rw [z] at h2; omega
    · omega
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv <;> obtain ⟨i, rfl, -⟩ := (mem_upward _ _ _).mp hv <;>
      exact ⟨i, rfl⟩

theorem single_has (hX : X.Holds y) (e : single X n = some vs) : value y n ∈ vs := by
  unfold single at e
  cases p : (X.find n).pointed with
  | none => rw [p] at e; nomatch e
  | some a =>
    rw [p] at e
    cases e
    rw [value, (hX.find n).pointed p, ← Num.written_eq]
    exact .head _

/-- Values without repetition that are numbers. -/
def Numbers (vs : List Value) : Prop := vs.Nodup ∧ ∀ v ∈ vs, ∃ q, v = .number q

theorem single_once (e : single X n = some vs) : Numbers vs := by
  unfold single at e
  cases p : (X.find n).pointed with
  | none => rw [p] at e; nomatch e
  | some a =>
    rw [p] at e
    cases e
    refine ⟨List.nodup_cons.mpr ⟨nofun, .nil⟩, fun v hv => ⟨a.value, ?_⟩⟩
    rw [List.mem_singleton.mp hv, Num.written_eq]

theorem solved_some (e : s.solved X n = some vs) : ∃ c ∈ s.claims, ∃ qs,
    c.roots X n = some qs ∧ vs = once (qs.map Value.number) := by
  obtain ⟨qs, k, rfl⟩ := Option.map_eq_some_iff.mp e
  generalize s.claims = cs at k ⊢
  induction cs with
  | nil => nomatch k
  | cons c cs ih =>
    dsimp only at k
    cases m : c.roots X n with
    | none =>
      rw [m] at k
      obtain ⟨d, hd, h⟩ := ih k
      exact ⟨d, .tail _ hd, h⟩
    | some ws => rw [m] at k; cases k; exact ⟨c, .head _, _, m, rfl⟩

theorem Fits.solved (h : s.Fits y) (hX : X.Holds y) (e : s.solved X n = some vs) :
    value y n ∈ vs := by
  obtain ⟨c, hc, qs, e', rfl⟩ := solved_some e
  exact mem_once.mpr (List.mem_map_of_mem ((h c hc X hX).2.2 n qs e'))

theorem solved_once (e : s.solved X n = some vs) : Numbers vs := by
  obtain ⟨-, -, qs, -, rfl⟩ := solved_some e
  refine ⟨nodup_once _, fun v hv => ?_⟩
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp (mem_once.mp hv)
  exact ⟨q, rfl⟩

theorem sides_some (e : s.sides X n = some vs) : ∃ a b,
    s.half X n false 0 [] (fun X => single X n) = some a ∧
    s.half X n true 0 [] (fun X => single X n) = some b ∧ vs = once (a ++ b) := by
  unfold Search.sides at e
  dsimp only at e
  generalize s.half X n false 0 [] _ = p at e
  generalize s.half X n true 0 [] _ = q at e
  cases p with
  | none => nomatch e
  | some a =>
    cases q with
    | none => nomatch e
    | some b => cases e; exact ⟨a, b, rfl, rfl, rfl⟩

theorem Fits.sides (h : s.Fits y) (hX : X.Holds y) (e : s.sides X n = some vs) :
    value y n ∈ vs := by
  obtain ⟨a, b, ha, hb, rfl⟩ := sides_some e
  rw [mem_once, List.mem_append]
  rcases Rat.le_total (a := 0) (b := number y n) with k | k
  · obtain ⟨Z, e, hZ⟩ := h.half hX (up := true) (t := 0) k [] (fun X => single X n)
    exact .inr (single_has hZ (e.symm.trans hb))
  · obtain ⟨Z, e, hZ⟩ :=
      h.half hX (up := false) (t := 0) (Rat.neg_le_neg k) [] (fun X => single X n)
    exact .inl (single_has hZ (e.symm.trans ha))

theorem half_once {up : Bool} {t : Int} (e : s.half X n up t [] (fun X => single X n) = some vs) :
    ∀ v ∈ vs, ∃ q, v = .number q := by
  unfold Search.half at e
  cases k : ((X.cut n (beyond up t)).rec .none s.squeeze : Option Box) with
  | none => rw [k] at e; cases e; nofun
  | some Z => rw [k] at e; exact (single_once e).2

theorem sides_once (e : s.sides X n = some vs) : Numbers vs := by
  obtain ⟨a, b, ha, hb, rfl⟩ := sides_some e
  refine ⟨nodup_once _, fun v hv => ?_⟩
  rcases List.mem_append.mp (mem_once.mp hv) with hv | hv
  · exact half_once ha v hv
  · exact half_once hb v hv

/-- The values in a list are integers, or numbers if the name need not be an integer. -/
def Listed (s : Search) (n : Nat) (vs : List Value) : Prop :=
  vs.Nodup ∧ ∀ v ∈ vs, (∃ i, v = .int i) ∨ (member n s.integers = false ∧ ∃ q, v = .number q)

theorem list_once (e : s.list X n = some vs) : Listed s n vs := by
  have whole (h : vs.Nodup ∧ ∀ v ∈ vs, ∃ i, v = .int i) : Listed s n vs :=
    ⟨h.1, fun v hv => .inl (h.2 v hv)⟩
  have segment (k : Nat) (a : Int) (e : upward k a = vs) : Listed s n vs := by
    subst e
    exact whole ⟨upward_once _ _, fun v hv => by
      obtain ⟨i, rfl, -⟩ := (mem_upward _ _ _).mp hv; exact ⟨i, rfl⟩⟩
  have range (up : Bool) (e : (s.range n up X).map (fun p => upward p.2 p.1) = some vs) :
      Listed s n vs := by
    obtain ⟨p, -, e⟩ := Option.map_eq_some_iff.mp e
    exact segment _ _ e
  unfold Search.list at e
  dsimp only at e
  cases w : (X.find n).whole <;> rw [w] at e
  · dsimp only at e
    cases m : member n s.integers <;> rw [m] at e
    · have number (h : Numbers vs) : Listed s n vs := ⟨h.1, fun v hv => .inr ⟨m, h.2 v hv⟩⟩
      dsimp only at e
      cases k : single X n with
      | none =>
        rw [k] at e
        cases k' : s.sides X n with
        | none => rw [k'] at e; exact number (solved_once e)
        | some ws => rw [k'] at e; cases e; exact number (sides_once k')
      | some ws => rw [k] at e; cases e; exact number (single_once k)
    · nomatch e
  · dsimp only at e
    cases k : (X.find n).size with
    | none => rw [k] at e; nomatch e
    | some k' =>
      rw [k] at e
      dsimp only at e
      cases k1 : Nat.ble k' 4 <;> rw [k1] at e
      · dsimp only at e
        cases k2 : (X.find n).low.nonneg <;> rw [k2] at e
        · dsimp only at e
          cases k3 : (X.find n).high.positive <;> rw [k3] at e
          · exact whole (halves_once e)
          · exact range _ e
        · exact range _ e
      · cases e; exact segment _ _ rfl

theorem size_within {I : Interval} {i : Int} (w : I.whole = true) (h : I.Has (i : Rat)) {k : Nat}
    (e : I.size = some k) : Within (I.low.start, k) i := by
  unfold Interval.size at e
  rw [w] at e
  cases ha : I.low with
  | none => rw [ha] at e; nomatch e
  | some a =>
    cases hb : I.high with
    | none => rw [ha, hb] at e; nomatch e
    | some b =>
      rw [ha, hb] at e
      cases e
      have h1 := start_le (h.low a ha)
      have h2 := neg_start_le (h.high b hb)
      refine ⟨h1, ?_⟩
      show i < a.ceil.top +
        ((Int.toNat_k (Int.sub_k 1 (Int.add_k a.ceil.top b.ceil.top)) : Nat) : Int)
      rw [Int.toNat_k_eq, Int.sub_k_eq, Int.add_k_eq]
      show i < a.ceil.top + ((1 - (a.ceil.top + b.ceil.top)).toNat : Int)
      omega

theorem Fits.list (h : s.Fits y) (hX : X.Holds y) (e : s.list X n = some vs) : value y n ∈ vs := by
  unfold Search.list at e
  dsimp only at e
  cases w : (X.find n).whole <;> rw [w] at e
  · dsimp only at e
    cases m : member n s.integers <;> rw [m] at e
    · dsimp only at e
      cases k : single X n with
      | none =>
        rw [k] at e
        cases k' : s.sides X n with
        | none => rw [k'] at e; exact h.solved hX e
        | some ws => rw [k'] at e; cases e; exact h.sides hX k'
      | some ws => rw [k] at e; cases e; exact single_has hX k
    · nomatch e
  · obtain ⟨i, hi⟩ := (hX.find n).whole w
    have range (up : Bool) (e : (s.range n up X).map (fun p => upward p.2 p.1) = some vs) :
        value y n ∈ vs := by
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp e
      rw [value, hi, number_int]
      exact (mem_upward _ _ _).mpr ⟨i, rfl, h.range hX hi hp⟩
    dsimp only at e
    cases k : (X.find n).size with
    | none => rw [k] at e; nomatch e
    | some k' =>
      rw [k] at e
      dsimp only at e
      cases k1 : Nat.ble k' 4 <;> rw [k1] at e
      · dsimp only at e
        cases k2 : (X.find n).low.nonneg <;> rw [k2] at e
        · dsimp only at e
          cases k3 : (X.find n).high.positive <;> rw [k3] at e
          · exact h.halves hX hi e
          · exact range _ e
        · exact range _ e
      · cases e
        rw [value, hi, number_int]
        exact (mem_upward _ _ _).mpr ⟨i, rfl, size_within w (hi ▸ hX.find n) k⟩

end Search

/-- A limit is right for a row that satisfies the conditions. -/
def Limit.Right (y : Env) : Limit → Prop
  | .never => False
  | .among n vs X => X.Holds y ∧ Search.value y n ∈ vs
  | .open => True

/-- The values of a limit are those of one of the names. -/
def Limit.Once (s : Search) : Limit → Prop
  | .among n vs _ => n ∈ s.names ∧ s.Listed n vs
  | _ => True

namespace Search
variable {s : Search} {y : Env} {X : Box} {n : Nat} {vs : List Value}

theorem Fits.first (h : s.Fits y) (hX : X.Holds y) : (ns : List Nat) → (s.first X ns).Right y
  | [] => trivial
  | n :: ns => by
    show Limit.Right y ((s.list X n).rec (s.first X ns) fun vs => .among n vs X)
    cases e : s.list X n with
    | none => exact h.first hX ns
    | some vs => exact ⟨hX, h.list hX e⟩

theorem first_once : (ns : List Nat) → (∀ n ∈ ns, n ∈ s.names) → (s.first X ns).Once s
  | [], _ => trivial
  | n :: ns, h => by
    show Limit.Once s ((s.list X n).rec (s.first X ns) fun vs => .among n vs X)
    cases e : s.list X n with
    | none => exact first_once ns fun m hm => h m (.tail _ hm)
    | some vs => exact ⟨h n (.head _), list_once e⟩

theorem Fits.shave (h : s.Fits y) (hX : X.Holds y) {up : Bool} {R : Option Box}
    (e : s.shave X n up = some R) : ∃ Z, R = some Z ∧ Z.Holds y := by
  unfold Search.shave at e
  cases w : (X.find n).whole <;> rw [w] at e
  · nomatch e
  · obtain ⟨i, hi⟩ := (hX.find n).whole w
    dsimp only at e
    cases a : (if% up then (X.find n).high else (X.find n).low) with
    | none => rw [a] at e; nomatch e
    | some a' =>
      rw [a] at e
      dsimp only at e
      rw [integer_eq] at e
      generalize Int.add_k a'.ceil.top 1 = t at e
      cases k : s.fails (X.cut n (before (Bool.not up) t)) <;> rw [k] at e <;> cases e
      refine hX.cut (Classical.byContradiction fun b => ?_)
      rw [hi] at b
      obtain ⟨Z, e, hZ⟩ := hX.cut (hi ▸ before_has b)
      rw [e, h.fails hZ] at k
      nomatch k

theorem Fits.shaved (h : s.Fits y) (hX : X.Holds y) : (ns : List Nat) → {R : Option Box} →
    s.shaved X ns = some R → ∃ Z, R = some Z ∧ Z.Holds y
  | [], _, e => nomatch e
  | n :: ns, R, e => by
    change ((s.shave X n false).rec ((s.shave X n true).rec (s.shaved X ns) some) some :
      Option (Option Box)) = some R at e
    cases k : s.shave X n false with
    | some Z => rw [k] at e; cases e; exact h.shave hX k
    | none =>
      rw [k] at e
      dsimp only at e
      cases k : s.shave X n true with
      | some Z => rw [k] at e; cases e; exact h.shave hX k
      | none => rw [k] at e; exact h.shaved hX ns e

theorem fewest_mem : (ns : List Nat) → {p : Nat × Nat} → fewest X ns = some p → p.2 ∈ ns
  | [], _, e => nomatch e
  | n :: ns, p, e => by
    change ((X.find n).size.rec (fewest X ns) (fun k => natural k fun k => (fewest X ns).rec
      (some (k, n)) fun p => if% Nat.ble k p.1 then some (k, n) else some p) :
        Option (Nat × Nat)) = some p at e
    cases k : (X.find n).size with
    | none => rw [k] at e; exact .tail _ (fewest_mem ns e)
    | some k' =>
      rw [k] at e
      dsimp only at e
      rw [natural_eq] at e
      cases q : fewest X ns with
      | none => rw [q] at e; cases e; exact .head _
      | some q' =>
        rw [q] at e
        dsimp only at e
        cases b : Nat.ble k' q'.1 <;> rw [b] at e <;> cases e
        · exact .tail _ (fewest_mem ns q)
        · exact .head _

theorem Fits.probes (h : s.Fits y) : (ns : List Nat) → {X : Box} → X.Holds y →
    ∃ Z, s.probes ns X = some Z ∧ Z.Holds y
  | [], X, hX => ⟨X, rfl, hX⟩
  | n :: ns, X, hX => by
    obtain ⟨Z, e, hZ⟩ := h.probe (n := n) hX
    show ∃ W, (s.probe n X).rec none (s.probes ns) = some W ∧ _
    rw [e]
    exact h.probes ns hZ

theorem Fits.pick (h : s.Fits y) (hX : X.Holds y) {other : Limit} (k : other.Right y) :
    (s.pick X other).Right y := by
  unfold Search.pick
  cases fewest X s.names with
  | none => exact k
  | some p =>
    dsimp only
    cases e : s.list X p.2 with
    | none => exact k
    | some vs => exact ⟨hX, h.list hX e⟩

theorem pick_once {other : Limit} (k : other.Once s) : (s.pick X other).Once s := by
  unfold Search.pick
  cases e : fewest X s.names with
  | none => exact k
  | some p =>
    dsimp only
    cases e' : s.list X p.2 with
    | none => exact k
    | some vs => exact ⟨fewest_mem _ e, list_once e'⟩

theorem Fits.limit (h : s.Fits y) : (k : Nat) → {X : Box} → X.Holds y → (s.limit k X).Right y
  | 0, _, _ => trivial
  | k + 1, X, hX => by
    obtain ⟨Y, e, hY⟩ := h.squeeze hX
    obtain ⟨Z, e', hZ⟩ := h.probes s.names hY
    show Limit.Right y ((s.squeeze X).rec .never fun X =>
      s.pick X <| (s.probes s.names X).rec .never
      fun X => s.pick X <| (s.shaved X s.names).rec (s.first X s.names) fun X =>
        X.rec .never (s.limit k))
    rw [e]
    refine h.pick hY ?_
    rw [e']
    refine h.pick hZ ?_
    cases e : s.shaved Z s.names with
    | none => exact h.first hZ _
    | some R =>
      obtain ⟨W, rfl, hW⟩ := h.shaved hZ _ e
      exact h.limit k hW

theorem limit_once : (k : Nat) → (X : Box) → (s.limit k X).Once s
  | 0, _ => trivial
  | k + 1, X => by
    show Limit.Once s ((s.squeeze X).rec .never fun X => s.pick X <| (s.probes s.names X).rec .never
      fun X => s.pick X <| (s.shaved X s.names).rec (s.first X s.names) fun X =>
        X.rec .never (s.limit k))
    cases s.squeeze X with
    | none => trivial
    | some Y =>
      refine pick_once ?_
      cases s.probes s.names Y with
      | none => trivial
      | some Z =>
        refine pick_once ?_
        cases s.shaved Z s.names with
        | none => exact first_once _ fun _ h => h
        | some R =>
          cases R with
          | none => trivial
          | some W => exact limit_once k W

end Search

/-! ### The search is right -/

/-- `D` says which values an item can have in a row. -/
structure Item.Right (i : Item) (D : Env → Value → Prop) : Prop where
  depends : ∀ a b, Agree i.names a b → D a = D b
  listed : ∀ f, i.values = some f → ∀ r vs, f r = some vs → vs.Nodup ∧ ∀ v, v ∈ vs ↔ D r v
  start : ∀ I, i.start = some I → ∀ r v, D r v → ∃ q, v = .number q ∧ I.Has q
  claim : ∀ c, i.claim = some c → ∀ g r y, Completes g r y →
    (∃ v, y.lookup i.name = some v ∧ D y v) → (c g r).Holds y
  guess : ∀ f, i.guess = some f → ∀ g r y, Completes g r y →
    (∃ v, y.lookup i.name = some v ∧ D y v) → (f g r).Sound (y.lookup i.name) y
  endless : i.values = none → ∃ I, i.start = some I ∧ ∀ r v,
    D r v ↔ if I.whole then ∃ j, v = .int j else ∃ q, v = .number q

/-- `P` says whether a condition is true in a row. -/
structure Clause.Right (c : Clause) (P : Env → Prop) : Prop where
  depends : ∀ a b, Agree c.names a b → P a = P b
  holds : ∀ r b, c.holds r = some b → (P r ↔ b = true)
  claim : ∀ g r y, Completes g r y → P y → (c.claim g r).Holds y

section
variable (D : Item → Env → Value → Prop) (P : Clause → Env → Prop)

/-- Every name has one of its values and every condition is true. -/
def Solves (is : List Item) (ps : List Clause) (y : Env) : Prop :=
  (∀ i ∈ is, ∃ v, y.lookup i.name = some v ∧ D i y v) ∧ ∀ p ∈ ps, P p y

/-- `y` has the values of `r`, up to some names. -/
def Extends (ns : List Nat) (r y : Env) : Prop := ∀ n, n ∉ ns → y.lookup n = r.lookup n

/-- What a search finds are solutions that differ from each other. If nothing is open, it finds
all of them. -/
structure Found (is : List Item) (ps : List Clause) (X : Box) (r : Env) (l : List (Option Env)) :
    Prop where
  sound : ∀ y, some y ∈ l → (∃ z, y = z ++ r ∧ ∀ n, n ∈ named z ↔ n ∈ is.map Item.name) ∧
    Solves D P is ps y
  complete : none ∉ l → ∀ y, Extends (is.map Item.name) r y → Solves D P is ps y → X.Holds y →
    ∃ x, some x ∈ l ∧ ∀ n, x.lookup n = y.lookup n
  once : l.Pairwise fun a b => ∀ c d, a = some c → b = some d →
    ∃ n ∈ is.map Item.name, c.lookup n ≠ d.lookup n

variable {D P} {is : List Item} {ps : List Clause} {X : Box} {r : Env}

theorem found_open : Found D P is ps X r [none] where
  sound _ h := nomatch List.mem_singleton.mp h
  complete h := absurd (.head _) h
  once := List.pairwise_singleton _ _

theorem found_nothing (h : ∀ y, Extends (is.map Item.name) r y → Solves D P is ps y →
    ¬ X.Holds y) : Found D P is ps X r [] where
  sound _ h := absurd h List.not_mem_nil
  complete _ _ k hy hX := absurd hX (h _ k hy)
  once := .nil

theorem found_row (r : Env) : Found D P [] [] X r [some r] where
  sound _ h := by
    cases List.mem_singleton.mp h
    exact ⟨⟨[], rfl, fun n => .rfl⟩, List.forall_mem_nil _, List.forall_mem_nil _⟩
  complete _ _ k _ _ := ⟨r, .head _, fun n => (k n List.not_mem_nil).symm⟩
  once := List.pairwise_singleton _ _

end

/-! ### Conditions -/

theorem judge_true {r : Env} : {ps : List Clause} → judge ps r = some true →
    ∀ p ∈ ps, p.holds r = some true
  | [], _ => List.forall_mem_nil _
  | p :: ps, h => by
    change ((p.holds r).rec ((judge ps r).rec none fun b => if% b then none else some false)
      fun b => if% b then judge ps r else some false : Option Bool) = some true at h
    cases e : p.holds r with
    | none =>
      rw [e] at h
      cases k : judge ps r with
      | none => rw [k] at h; nomatch h
      | some b => rw [k] at h; cases b <;> nomatch h
    | some b =>
      rw [e] at h
      cases b with
      | false => nomatch h
      | true => exact List.forall_mem_cons.mpr ⟨e, judge_true h⟩

theorem judge_false {r : Env} : {ps : List Clause} → judge ps r = some false →
    ∃ p ∈ ps, p.holds r = some false
  | [], h => nomatch h
  | p :: ps, h => by
    change ((p.holds r).rec ((judge ps r).rec none fun b => if% b then none else some false)
      fun b => if% b then judge ps r else some false : Option Bool) = some false at h
    cases e : p.holds r with
    | none =>
      rw [e] at h
      cases k : judge ps r with
      | none => rw [k] at h; nomatch h
      | some b =>
        rw [k] at h
        cases b with
        | true => nomatch h
        | false =>
          obtain ⟨q, hq, e⟩ := judge_false k
          exact ⟨q, .tail _ hq, e⟩
    | some b =>
      rw [e] at h
      cases b with
      | false => exact ⟨p, .head _, e⟩
      | true =>
        obtain ⟨q, hq, e⟩ := judge_false h
        exact ⟨q, .tail _ hq, e⟩

theorem after_some {b : Option Bool} {l : List (Option Env)} {y : Env} (h : some y ∈ after b l) :
    b = some true ∧ some y ∈ l := by
  cases b with
  | none => cases l with
    | nil => exact absurd h List.not_mem_nil
    | cons _ _ => nomatch List.mem_singleton.mp h
  | some b => cases b with
    | false => exact absurd h List.not_mem_nil
    | true => exact ⟨rfl, h⟩

theorem after_none {b : Option Bool} {l : List (Option Env)} (h : none ∉ after b l) :
    b = some false ∨ none ∉ l ∧ ∀ x ∈ l, x ∈ after b l := by
  cases b with
  | none => cases l with
    | nil => exact .inr ⟨List.not_mem_nil, List.forall_mem_nil _⟩
    | cons _ _ => exact absurd (.head _) h
  | some b => cases b with
    | false => exact .inl rfl
    | true => exact .inr ⟨h, fun _ k => k⟩

theorem after_pairwise {R : Option Env → Option Env → Prop} {b : Option Bool}
    {l : List (Option Env)} (h : l.Pairwise R) : (after b l).Pairwise R := by
  cases b with
  | none => cases l with
    | nil => exact .nil
    | cons _ _ => exact List.pairwise_singleton _ _
  | some b => cases b with
    | false => exact .nil
    | true => exact h

theorem forced_eq {α : Type} (v : Value) (f : Value → α) : forced v f = f v := by
  cases v with
  | int i => exact integer_eq i fun i => f (.int i)
  | ratio q =>
    show integer q.num (fun n => natural q.den fun d => f (.ratio (mkRat n d))) = _
    rw [integer_eq, natural_eq, Rat.mkRat_self]
  | _ => rfl

/-! ### One step -/

theorem keeps {a b : Nat} : (!Nat.beq a b) = true ↔ a ≠ b := by
  cases e : Nat.beq a b
  · exact ⟨fun _ => Nat.ne_of_beq_eq_false e, fun _ => rfl⟩
  · exact ⟨nofun, fun h => absurd (Nat.eq_of_beq_eq_true e) h⟩

theorem eq_of_map {α β : Type} (f : α → β) : {l : List α} → (l.map f).Nodup → {a b : α} →
    a ∈ l → b ∈ l → f a = f b → a = b
  | c :: l, nd, a, b, ha, hb, e => by
    have nd := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (by rw [e]; exact List.mem_map_of_mem hb') nd.1
    · exact absurd (by rw [← e]; exact List.mem_map_of_mem ha') nd.1
    · exact eq_of_map f nd.2 ha' hb' e

section
variable {D : Item → Env → Value → Prop} {P : Clause → Env → Prop} {is : List Item}
  {ps : List Clause} {X Z : Box} {r : Env}

/-- What a search finds, for all questions about these items and conditions. -/
def Finds (D : Item → Env → Value → Prop) (P : Clause → Env → Prop)
    (go : List Item → List Clause → Box → Env → List (Option Env)) : Prop :=
  ∀ is ps X r, (is.map Item.name).Nodup → (∀ i ∈ is, i.Right (D i)) → (∀ p ∈ ps, p.Right (P p)) →
    (∀ p ∈ ps, ready (is.map Item.name) p.names = false) → Found D P is ps X r (go is ps X r)

theorem extend_found {go} (h : Finds D P go) (nd : (is.map Item.name).Nodup)
    (hi : ∀ i ∈ is, i.Right (D i)) (hp : ∀ p ∈ ps, p.Right (P p)) {i : Item} (mi : i ∈ is)
    {vs : List Value} (once : vs.Nodup)
    (sound : ∀ v ∈ vs, ∀ y, Extends (is.map Item.name) r y → D i y v)
    (complete : ∀ y, Extends (is.map Item.name) r y → Solves D P is ps y → X.Holds y →
      Z.Holds y ∧ ∃ v ∈ vs, y.lookup i.name = some v) :
    Found D P is ps X r (extend go is ps r i.name vs Z) := by
  unfold extend
  dsimp only
  generalize hr : (is.filter fun j => !Nat.beq j.name i.name) = rest
  generalize hl : List.filter (fun p : Clause => p.names.contains i.name) _ ++ _ = later
  have rest_iff (j : Item) : j ∈ rest ↔ j ∈ is ∧ j.name ≠ i.name := by
    rw [← hr, List.mem_filter, keeps]
  have wait_iff (n : Nat) : n ∈ rest.map Item.name ↔ n ∈ is.map Item.name ∧ n ≠ i.name := by
    simp only [List.mem_map, rest_iff]
    exact ⟨fun ⟨j, ⟨h1, h2⟩, e⟩ => ⟨⟨j, h1, e⟩, e ▸ h2⟩,
      fun ⟨⟨j, h1, e⟩, h2⟩ => ⟨j, ⟨h1, e ▸ h2⟩, e⟩⟩
  have later_iff (p : Clause) :
      p ∈ later ↔ p ∈ ps ∧ ready (rest.map Item.name) p.names = false := by
    rw [← hl, List.mem_append, List.mem_filter, List.mem_filter, List.mem_filter]
    cases p.names.contains i.name <;> simp
  have found (v : Value) := h rest later (Z.filter fun p => !Nat.beq p.1 i.name) ((i.name, v) :: r)
    (nd.sublist (hr ▸ List.filter_sublist.map _)) (fun j hj => hi j ((rest_iff j).mp hj).1)
    (fun p hp' => hp p ((later_iff p).mp hp').1) fun p hp' => ((later_iff p).mp hp').2
  have outer {y : Env} {v : Value} (h : Extends (rest.map Item.name) ((i.name, v) :: r) y) :
      Extends (is.map Item.name) r y := fun n hn => by
    have ne : n ≠ i.name := fun e => hn (e ▸ List.mem_map_of_mem mi)
    rw [h n fun k => hn ((wait_iff n).mp k).1, List.lookup, beq_false_of_ne ne]
  have here {y : Env} {v : Value} (h : Extends (rest.map Item.name) ((i.name, v) :: r) y) :
      y.lookup i.name = some v := by
    rw [h _ fun k => ((wait_iff _).mp k).2 rfl, List.lookup, beq_self_eq_true]
  have now {y : Env} {v : Value} (h : Extends (rest.map Item.name) ((i.name, v) :: r) y)
      {p : Clause} (hp' : p ∈ ps) (k : ready (rest.map Item.name) p.names = true) :
      P p y = P p ((i.name, v) :: r) :=
    (hp p hp').depends _ _ fun n hn => h n (ready_iff.mp k n hn)
  have inside {y : Env} {v : Value} (h : some y ∈ go rest later
      (Z.filter fun p => !Nat.beq p.1 i.name) ((i.name, v) :: r)) :
      Extends (rest.map Item.name) ((i.name, v) :: r) y := by
    obtain ⟨⟨z, rfl, hz⟩, -⟩ := (found v).sound y h
    intro n hn
    rw [List.lookup_append, lookup_none fun k => hn ((hz n).mp k)]
    rfl
  constructor
  · intro y hy
    obtain ⟨v, hv, hy⟩ := List.mem_flatMap.mp hy
    rw [forced_eq] at hy
    obtain ⟨tests, hy⟩ := after_some hy
    have ext := inside hy
    obtain ⟨⟨z, e, hz⟩, h1, h2⟩ := (found v).sound y hy
    refine ⟨⟨z ++ [(i.name, v)], by rw [e, List.append_assoc]; rfl, fun n => ?_⟩, fun j hj => ?_,
      fun p hp' => ?_⟩
    · rw [named, List.map_append, List.mem_append, ← named, hz, wait_iff]
      constructor
      · rintro (h | h)
        · exact h.1
        · rw [List.mem_singleton.mp h]; exact List.mem_map_of_mem mi
      · intro h
        by_cases e : n = i.name
        · exact .inr (List.mem_singleton.mpr e)
        · exact .inl ⟨h, e⟩
    · by_cases e : j.name = i.name
      · cases eq_of_map _ nd hj mi e
        exact ⟨v, here ext, sound v hv y (outer ext)⟩
      · exact h1 j ((rest_iff j).mpr ⟨hj, e⟩)
    · cases k : ready (rest.map Item.name) p.names
      · exact h2 p ((later_iff p).mpr ⟨hp', k⟩)
      · rw [now ext hp' k]
        exact ((hp p hp').holds _ _ (judge_true tests p (List.mem_filter.mpr ⟨hp', k⟩))).mpr rfl
  · intro none_mem y ext hy hX
    obtain ⟨hZ, v, hv, e⟩ := complete y ext hy hX
    have ext' : Extends (rest.map Item.name) ((i.name, v) :: r) y := fun n hn => by
      by_cases k : n = i.name
      · rw [k, e, List.lookup, beq_self_eq_true]
      · rw [List.lookup, beq_false_of_ne k]
        exact ext n fun h => hn ((wait_iff n).mpr ⟨h, k⟩)
    have closed : none ∉ after (judge (ps.filter fun p => ready (rest.map Item.name) p.names)
        ((i.name, v) :: r)) (go rest later (Z.filter fun p => !Nat.beq p.1 i.name)
          ((i.name, v) :: r)) := fun h => none_mem (List.mem_flatMap.mpr ⟨v, hv, by
            rw [forced_eq]; exact h⟩)
    have solves : Solves D P rest later y :=
      ⟨fun j hj => hy.1 j ((rest_iff j).mp hj).1, fun p hp' => hy.2 p ((later_iff p).mp hp').1⟩
    have hZ : Box.Holds (Z.filter fun p => !Nat.beq p.1 i.name) y :=
      fun p hp' => hZ p (List.mem_filter.mp hp').1
    rcases after_none closed with h | ⟨h, all⟩
    · obtain ⟨p, hp', e⟩ := judge_false h
      obtain ⟨hp', k⟩ := List.mem_filter.mp hp'
      have := ((hp p hp').holds _ _ e).mp (now ext' hp' k ▸ hy.2 p hp')
      nomatch this
    · obtain ⟨x, hx, same⟩ := (found v).complete h y ext' solves hZ
      refine ⟨x, List.mem_flatMap.mpr ⟨v, hv, ?_⟩, same⟩
      rw [forced_eq]
      exact all _ hx
  · refine List.pairwise_flatMap.mpr ⟨fun v _ => ?_, once.imp ?_⟩
    · rw [forced_eq]
      exact after_pairwise ((found v).once.imp fun h c d hc hd => by
        obtain ⟨n, hn, ne⟩ := h c d hc hd
        exact ⟨n, ((wait_iff n).mp hn).1, ne⟩)
    · intro v w ne a ha b hb c d hc hd
      subst hc hd
      rw [forced_eq] at ha hb
      refine ⟨i.name, List.mem_map_of_mem mi, ?_⟩
      rw [here (inside (after_some ha).2), here (inside (after_some hb).2)]
      exact fun e => ne (Option.some.inj e)

theorem settled_some {ws : List Nat} : {is : List Item} → {p : Nat × List Value} →
    settled r (listed ws is) = some p →
      ∃ i ∈ is, i.name = p.1 ∧ ready ws i.names = true ∧ ∃ f, i.values = some f ∧ f r = some p.2
  | i :: is, p, h => by
    change settled r (i.values.rec (listed ws is) fun vs =>
      if% ready ws i.names then (i.name, vs) :: listed ws is else listed ws is) = some p at h
    have rest (h : settled r (listed ws is) = some p) : ∃ j ∈ i :: is, j.name = p.1 ∧
        ready ws j.names = true ∧ ∃ f, j.values = some f ∧ f r = some p.2 := by
      obtain ⟨j, hj, k⟩ := settled_some h
      exact ⟨j, .tail _ hj, k⟩
    cases e : i.values with
    | none => rw [e] at h; exact rest h
    | some f =>
      rw [e] at h
      dsimp only at h
      cases k : ready ws i.names <;> rw [k] at h
      · exact rest h
      · change (f r).rec (settled r (listed ws is)) (fun vs => some (i.name, vs)) = some p at h
        cases v : f r with
        | none => rw [v] at h; exact rest h
        | some vs => rw [v] at h; cases h; exact ⟨i, .head _, rfl, k, f, e, v⟩

/-- A solution completes the row, and all numbers in it are numbers. -/
theorem Solves.completes {y : Env} (hi : ∀ i ∈ is, i.Right (D i))
    (ext : Extends (is.map Item.name) r y) (hy : Solves D P is ps y) :
    Completes (Gap.of is) r y := by
  unfold Gap.of
  generalize is.filterMap Item.guess = fs
  induction fs with
  | nil =>
    refine ⟨ext, fun n hn => ?_, List.forall_mem_nil _⟩
    obtain ⟨i, hm, rfl⟩ := List.mem_map.mp hn
    obtain ⟨hm, k⟩ := List.mem_filter.mp hm
    obtain ⟨v, e, hv⟩ := hy.1 i hm
    obtain ⟨I, hI⟩ := Option.isSome_iff_exists.mp k
    obtain ⟨q, rfl, -⟩ := (hi i hm).start I hI y v hv
    exact ⟨q, e⟩
  | cons _ _ ih =>
    refine ⟨ih.same, ih.numbers, fun p hp => ?_⟩
    obtain ⟨i, hm, e⟩ := List.mem_filterMap.mp hp
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp e
    exact (hi i hm).guess f hf _ _ _ ih (hy.1 i hm)

theorem Solves.fits {y : Env} (hi : ∀ i ∈ is, i.Right (D i)) (hp : ∀ p ∈ ps, p.Right (P p))
    (ext : Extends (is.map Item.name) r y) (hy : Solves D P is ps y) :
    (Search.of is ps r).Fits y := fun c hc => by
  have whole := hy.completes hi ext
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨i, hm, e⟩ := List.mem_filterMap.mp hf
    exact (hi i hm).claim f e _ _ _ whole (hy.1 i hm)
  · obtain ⟨p, hm, rfl⟩ := List.mem_map.mp hf
    exact (hp p hm).claim _ _ _ whole (hy.2 p hm)

theorem seek_finds : (k : Nat) → Finds D P (seek k)
  | 0 => fun _ _ _ _ _ _ _ _ => found_open
  | k + 1 => by
    intro is ps X r nd hi hp waits
    cases is with
    | nil =>
      cases ps with
      | nil => exact found_row r
      | cons p ps =>
        have e : ready (([] : List Item).map Item.name) p.names = true :=
          ready_iff.mpr fun _ _ h => nomatch h
        rw [waits p (.head _)] at e
        nomatch e
    | cons i is =>
      show Found D P _ _ _ _ ((settled r (listed ((i :: is).map Item.name) (i :: is))).rec
        (((Search.of (i :: is) ps r).limit 16 X).rec [] (extend (seek k) (i :: is) ps r) [none])
        fun p => extend (seek k) (i :: is) ps r p.1 p.2 X)
      generalize i :: is = is at *
      cases e : settled r (listed (is.map Item.name) is) with
      | some p =>
        obtain ⟨m, vs⟩ := p
        obtain ⟨j, hj, rfl, rd, f, hf, e'⟩ := settled_some e
        have hr := (hi j hj).listed f hf r vs e'
        have same {y : Env} (h : Extends (is.map Item.name) r y) : D j y = D j r :=
          (hi j hj).depends _ _ fun n hn => h n (ready_iff.mp rd n hn)
        refine extend_found (seek_finds k) nd hi hp hj hr.1
          (fun v hv y ext => same ext ▸ (hr.2 v).mp hv) fun y ext hy hX => ⟨hX, ?_⟩
        obtain ⟨v, hv, hd⟩ := hy.1 j hj
        exact ⟨v, (hr.2 v).mpr (same ext ▸ hd), hv⟩
      | none =>
        dsimp only
        have right {y : Env} (ext : Extends (is.map Item.name) r y) (hy : Solves D P is ps y)
          (hX : X.Holds y) := (hy.fits hi hp ext).limit 16 hX
        have once := Search.limit_once (s := Search.of is ps r) 16 X
        cases e : (Search.of is ps r).limit 16 X with
        | never =>
          rw [e] at right
          exact found_nothing fun y ext hy hX => right ext hy hX
        | «open» => exact found_open
        | among m vs Z =>
          rw [e] at right once
          obtain ⟨hm, nodup, hv⟩ := once
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
          obtain ⟨hj, k'⟩ := List.mem_filter.mp hj
          obtain ⟨I, hI, all⟩ := (hi j hj).endless (Option.isNone_iff_eq_none.mp k')
          refine extend_found (seek_finds k) nd hi hp hj nodup (fun v hv' y _ => (all y v).mpr ?_)
            fun y ext hy hX => ?_
          · rcases hv v hv' with ⟨i, rfl⟩ | ⟨no, h⟩
            · split
              · exact ⟨i, rfl⟩
              · exact ⟨i, (number_int i).symm⟩
            · rw [ite_eq_right fun w => ?_]
              · exact h
              · refine absurd (Guess.member_iff.mpr (List.mem_map.mpr ⟨j, List.mem_filter.mpr
                  ⟨hj, ?_⟩, rfl⟩)) (Bool.eq_false_iff.mp no)
                rw [Item.integral, hI]
                exact w
          · obtain ⟨hZ, mem⟩ := right ext hy hX
            refine ⟨hZ, _, mem, ?_⟩
            obtain ⟨v, e, hd⟩ := hy.1 j hj
            obtain ⟨q, rfl, -⟩ := (hi j hj).start I hI y v hd
            rw [e, Search.value, number, e, Option.bind_some, rational_number]
            rfl

/-- What `solve` finds are the solutions that extend a row. -/
theorem solve_found (nd : (is.map Item.name).Nodup) (hi : ∀ i ∈ is, i.Right (D i))
    (hp : ∀ p ∈ ps, p.Right (P p)) (r : Env) : Found D P is ps [] r (solve is ps r) := by
  have late (p : Clause) : p ∈ ps.filter (fun p => !ready (is.map Item.name) p.names) ↔
      p ∈ ps ∧ ready (is.map Item.name) p.names = false := by
    rw [List.mem_filter]; simp
  have found := seek_finds (D := D) (P := P) (is.length + 1) is _
    (is.filterMap fun i => i.start.map fun I => (i.name, I)) r nd hi
    (fun p h => hp p ((late p).mp h).1) fun p h => ((late p).mp h).2
  have same {y : Env} (ext : Extends (is.map Item.name) r y) {p : Clause} (h : p ∈ ps)
      (k : ready (is.map Item.name) p.names = true) : P p y = P p r :=
    (hp p h).depends _ _ fun n hn => ext n (ready_iff.mp k n hn)
  unfold solve
  constructor
  · intro y hy
    obtain ⟨tests, hy⟩ := after_some hy
    obtain ⟨⟨z, rfl, hz⟩, h1, h2⟩ := found.sound y hy
    have ext : Extends (is.map Item.name) r (z ++ r) := fun n hn => by
      rw [List.lookup_append, lookup_none fun k => hn ((hz n).mp k)]; rfl
    refine ⟨⟨z, rfl, hz⟩, h1, fun p h => ?_⟩
    cases k : ready (is.map Item.name) p.names
    · exact h2 p ((late p).mpr ⟨h, k⟩)
    · rw [same ext h k]
      exact ((hp p h).holds _ _ (judge_true tests p (List.mem_filter.mpr ⟨h, k⟩))).mpr rfl
  · intro none_mem y ext hy _
    rcases after_none none_mem with h | ⟨h, all⟩
    · obtain ⟨p, h, e⟩ := judge_false h
      obtain ⟨h, k⟩ := List.mem_filter.mp h
      nomatch ((hp p h).holds _ _ e).mp (same ext h k ▸ hy.2 p h)
    · obtain ⟨x, hx, e⟩ := found.complete h y ext
        ⟨hy.1, fun p h => hy.2 p ((late p).mp h).1⟩ (fun p h => by
          obtain ⟨i, hm, e⟩ := List.mem_filterMap.mp h
          obtain ⟨I, hI, rfl⟩ := Option.map_eq_some_iff.mp e
          obtain ⟨v, hv, hd⟩ := hy.1 i hm
          obtain ⟨q, rfl, hq⟩ := (hi i hm).start I hI y v hd
          show I.Has (number y i.name)
          rw [number, hv, Option.bind_some, rational_number]
          exact hq)
      exact ⟨x, all _ hx, e⟩
  · exact after_pairwise found.once

end

/-! ### Solutions as rows -/

section
variable {D : Item → Env → Value → Prop} {P : Clause → Env → Prop} {is : List Item}
  {ps : List Clause} {r : Env} {l : List (Option Env)}

theorem Solves.agree (hi : ∀ i ∈ is, i.Right (D i)) (hp : ∀ p ∈ ps, p.Right (P p)) {a b : Env}
    (h : ∀ n, a.lookup n = b.lookup n) (k : Solves D P is ps a) : Solves D P is ps b :=
  ⟨fun i m => by
    obtain ⟨v, hv, hd⟩ := k.1 i m
    exact ⟨v, h _ ▸ hv, (hi i m).depends a b (fun n _ => h n) ▸ hd⟩,
   fun p m => (hp p m).depends a b (fun n _ => h n) ▸ k.2 p m⟩

/-- A row that was found, with the names in their order. -/
theorem Found.row (h : Found D P is ps [] r l) {y : Env} (hy : some y ∈ l) :
    named (arrange (is.map Item.name) y) = is.map Item.name ∧
      ∀ n, (arrange (is.map Item.name) y ++ r).lookup n = y.lookup n := by
  have value : ∀ n ∈ is.map Item.name, ∃ v, y.lookup n = some v := by
    intro n hn
    obtain ⟨i, hm, rfl⟩ := List.mem_map.mp hn
    obtain ⟨v, hv, -⟩ := (h.sound y hy).2.1 i hm
    exact ⟨v, hv⟩
  refine ⟨named_arrange y _ value, fun n => ?_⟩
  rw [List.lookup_append, lookup_arrange]
  split
  · next hn =>
    obtain ⟨v, hv⟩ := value n hn
    rw [hv]; rfl
  · next hn =>
    obtain ⟨⟨z, rfl, hz⟩, -⟩ := h.sound y hy
    rw [List.lookup_append, lookup_none fun k => hn ((hz n).mp k)]

theorem extends_row {ns : List Nat} {x : Env} (h : named x = ns) : Extends ns r (x ++ r) :=
  fun n hn => by rw [List.lookup_append, lookup_none (h ▸ hn)]; rfl

/-- What a search finds are all solutions, if nothing is open. -/
theorem Found.listed (nd : (is.map Item.name).Nodup) (hi : ∀ i ∈ is, i.Right (D i))
    (hp : ∀ p ∈ ps, p.Right (P p)) (h : Found D P is ps [] r l) (closed : none ∉ l) :
    Listed (is.map Item.name) (fun x => named x = is.map Item.name ∧ Solves D P is ps (x ++ r)) r
      (l.filterMap id) := by
  have mem {y : Env} : y ∈ l.filterMap id ↔ some y ∈ l := by simp [List.mem_filterMap]
  refine ⟨?_, fun x => ?_, fun y hy => (h.row (mem.mp hy)).2⟩
  · refine List.Pairwise.map _ (fun a b k e => ?_) (List.pairwise_filterMap.mpr <|
      h.once.imp (S := fun a b => ∀ c, id a = some c → ∀ d, id b = some d →
        ∃ n ∈ is.map Item.name, c.lookup n ≠ d.lookup n) fun k c hc d hd => k c d hc hd)
    obtain ⟨n, hn, ne⟩ := k
    have := congrArg (List.lookup n) e
    rw [lookup_arrange, lookup_arrange, ite_eq_left hn, ite_eq_left hn] at this
    exact ne this
  · rw [List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have row := h.row (mem.mp hy)
      exact ⟨row.1, (h.sound y (mem.mp hy)).2.agree hi hp fun n => (row.2 n).symm⟩
    · rintro ⟨names, k⟩
      obtain ⟨y, hy, e⟩ := h.complete closed (x ++ r) (extends_row names) k (List.forall_mem_nil _)
      refine ⟨y, mem.mpr hy, ?_⟩
      rw [← names]
      refine arrange_self (names ▸ nd) fun n hn => ?_
      obtain ⟨v, hv⟩ := lookup_some hn
      rw [e, List.lookup_append, hv]
      rfl

theorem allRows_some {ys : List Env} (h : allRows l = some ys) :
    none ∉ l ∧ ys = l.filterMap id := by
  change (if% l.all Option.isSome then some (l.filterMap id) else none) = some ys at h
  cases e : l.all Option.isSome <;> rw [e] at h
  · nomatch h
  · exact ⟨fun m => (nomatch List.all_eq_true.mp e _ m), (Option.some.inj h).symm⟩

theorem anyRow_some {b : Bool} (h : anyRow l = some b) :
    (b = true ∧ ∃ y, some y ∈ l) ∨ b = false ∧ l = [] := by
  change (if% l.any Option.isSome then some true else if% l.isEmpty then some false else none) =
    some b at h
  cases e : l.any Option.isSome <;> rw [e] at h
  · cases l with
    | nil => exact .inr ⟨(Option.some.inj h).symm, rfl⟩
    | cons _ _ => nomatch h
  · obtain ⟨y, hy, k⟩ := List.any_eq_true.mp e
    obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.mp k
    exact .inl ⟨(Option.some.inj h).symm, y, hy⟩

/-- Whether there is a solution. -/
theorem Found.any (hi : ∀ i ∈ is, i.Right (D i)) (hp : ∀ p ∈ ps, p.Right (P p))
    (h : Found D P is ps [] r l) {b : Bool} (k : anyRow l = some b) :
    b = true ↔ ∃ x, named x = is.map Item.name ∧ Solves D P is ps (x ++ r) := by
  rcases anyRow_some k with ⟨rfl, y, hy⟩ | ⟨rfl, rfl⟩
  · have row := h.row hy
    exact ⟨fun _ => ⟨_, row.1, (h.sound y hy).2.agree hi hp fun n => (row.2 n).symm⟩, fun _ => rfl⟩
  · refine ⟨nofun, fun ⟨x, names, k⟩ => ?_⟩
    obtain ⟨_, hy, -⟩ := h.complete List.not_mem_nil (x ++ r) (extends_row names) k
      (List.forall_mem_nil _)
    exact absurd hy List.not_mem_nil

end

theorem row_lookup {ds : List (Nat × (Env → Value → Prop))} (nd : (ds.map Prod.fst).Nodup)
    {x r : Env} : Row ds (x ++ r) x ↔ named x = ds.map Prod.fst ∧
      ∀ d ∈ ds, ∃ v, (x ++ r).lookup d.1 = some v ∧ d.2 (x ++ r) v := by
  refine (row_iff nd).trans (and_congr_right fun names => forall_congr' fun d =>
    forall_congr' fun m => ?_)
  obtain ⟨v, hv⟩ := lookup_some (n := d.1) (x := x) (names ▸ List.mem_map_of_mem m)
  rw [List.lookup_append, hv]
  rfl

/-- A search finds the rows that are meant, for items and conditions that say what is meant. -/
theorem solve_right {I : List (Item × (Env → Value → Prop))} {C : List (Clause × (Env → Prop))}
    (hI : ∀ p ∈ I, p.1.Right p.2) (hC : ∀ p ∈ C, p.1.Right p.2)
    (nd : (I.map fun p => p.1.name).Nodup) (r : Env) : ∃ D P,
      Found D P (I.map Prod.fst) (C.map Prod.fst) [] r (solve (I.map Prod.fst) (C.map Prod.fst) r) ∧
      (∀ i ∈ I.map Prod.fst, i.Right (D i)) ∧ (∀ c ∈ C.map Prod.fst, c.Right (P c)) ∧
      ∀ y, Solves D P (I.map Prod.fst) (C.map Prod.fst) y ↔
        (∀ p ∈ I, ∃ v, y.lookup p.1.name = some v ∧ p.2 y v) ∧ ∀ p ∈ C, p.2 y := by
  let D (i : Item) (y : Env) (v : Value) : Prop := ∀ p ∈ I, p.1 = i → p.2 y v
  let P (c : Clause) (y : Env) : Prop := ∀ p ∈ C, p.1 = c → p.2 y
  have eq {p} (m : p ∈ I) : D p.1 = p.2 := funext fun y => funext fun v => propext
    ⟨fun h => h p m rfl, fun h q mq e => by
      cases eq_of_map (fun p => p.1.name) nd mq m (congrArg Item.name e); exact h⟩
  have hi : ∀ i ∈ I.map Prod.fst, i.Right (D i) :=
    List.forall_mem_map.mpr fun p m => eq m ▸ hI p m
  have hp : ∀ c ∈ C.map Prod.fst, c.Right (P c) := List.forall_mem_map.mpr fun p m =>
    { depends a b e := propext <| forall_congr' fun q => forall_congr' fun mq =>
        forall_congr' fun k => iff_of_eq ((hC q mq).depends a b (k ▸ e))
      holds r b e := ⟨fun h => ((hC p m).holds r b e).mp (h p m rfl), fun h q mq k =>
        ((hC q mq).holds r b (k ▸ e)).mpr h⟩
      claim g r y c h := (hC p m).claim g r y c (h p m rfl) }
  refine ⟨D, P, solve_found ?_ hi hp r, hi, hp, fun y => and_congr ?_ ?_⟩
  · rwa [List.map_map]
  · refine List.forall_mem_map.trans (forall_congr' fun p => forall_congr' fun m => ?_)
    rw [eq m]
  · exact ⟨fun h p m => h p.1 (List.mem_map_of_mem m) p m rfl, fun h c _ p m _ => h p m⟩

end Problema.General.Bounds
