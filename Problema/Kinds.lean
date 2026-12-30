import Problema.Verdict
/-!
The check of the kinds is right. `kind` finds what an expression calculates: a number, a truth
value or a label. The theorems say that no value of the expression has another kind, and that
each number has one form only. This is why a question means what it seems to say: numbers that
are equal are the same value, a rule or a claim is true, false or undefined but never a number,
and a cost is undefined only where one of its parts is.
-/

namespace Problema.General

/-! ### Values of a kind -/

/-- The value has its only form: a whole number never stands as a fraction. -/
def Value.Plain : Value → Prop
  | .ratio q => q.den ≠ 1
  | _ => True

/-- The value has the kind `k` and its only form. No value has the kind `nothing`. -/
def Kind.Holds (k : Kind) (v : Value) : Prop := v.kind = some k ∧ v.Plain

/-- In the row `x`, every name that the scope knows has a value of its kind, or no value. -/
def Scope.Holds (s : Scope) (x : Env) : Prop :=
  ∀ n k v, s.known.lookup n = some k → x.lookup n = some v → k.Holds v

theorem int_holds (i : Int) : Kind.number.Holds (.int i) := ⟨rfl, trivial⟩

theorem bit_holds (b : Bool) : Kind.truth.Holds (.bit b) := ⟨rfl, trivial⟩

theorem number_holds (q : Rat) : Kind.number.Holds (.number q) := by
  unfold Value.number
  split
  · exact int_holds _
  · next h => exact ⟨rfl, h⟩

theorem nothing_holds {v : Value} : ¬ Kind.nothing.Holds v := by
  rintro ⟨h, -⟩
  cases v <;> simp [Value.kind] at h

/-- A number has one form only: every value with a kind that is the number `q` is the same. -/
theorem Kind.Holds.one_form {k : Kind} {v : Value} {q : Rat} (h : k.Holds v)
    (hq : v.rational = some q) : v = .number q := by
  cases v with
  | int i => cases hq; exact (number_int i).symm
  | ratio r => cases hq; rw [Value.number, ite_eq_right h.2]
  | bit _ | word _ => cases hq

theorem Kind.Holds.number {v : Value} (h : Kind.number.Holds v) : ∃ q, v = .number q := by
  cases hq : v.rational with
  | some q => exact ⟨q, h.one_form hq⟩
  | none => cases v <;> simp_all [Kind.Holds, Value.kind, Value.rational]

theorem Kind.Holds.truth {v : Value} (h : Kind.truth.Holds v) : ∃ b, v = .bit b := by
  obtain ⟨h, -⟩ := h
  cases v <;> simp_all [Value.kind]

/-- A value of one of two kinds has the kind that they have in common. -/
theorem join_holds {j k l : Kind} (h : j.join k = some l) {v : Value} (hv : j.Holds v ∨ k.Holds v) :
    l.Holds v := by
  rcases hv with hv | hv <;> cases j <;> cases k <;> simp [Kind.join] at h <;> subst h <;>
    first | exact hv | exact absurd hv nothing_holds

theorem all_holds : {js : List Kind} → {k l : Kind} → Kind.all k js = some l → {v : Value} →
    (k.Holds v ∨ ∃ j ∈ js, j.Holds v) → l.Holds v
  | [], _, _, h, _, hv => by cases h; exact hv.resolve_right (by simp)
  | j :: js, k, l, h, v, hv => by
    obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
    refine all_holds h ?_
    rcases hv with hv | ⟨_, m, hv⟩
    · exact .inl (join_holds hi (.inl hv))
    · rcases List.mem_cons.mp m with rfl | m
      · exact .inl (join_holds hi (.inr hv))
      · exact .inr ⟨_, m, hv⟩

/-- A place that asks for the kind `k` only takes expressions with values of this kind. -/
theorem place_holds : {js : List Kind} → {k l : Kind} → Kind.all k js = some l → k ≠ .nothing →
    ∀ j ∈ js, ∀ {v}, j.Holds v → k.Holds v
  | i :: js, k, l, h, hk, j, m, v, hv => by
    obtain ⟨e, he, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl : e = k := by cases k <;> cases i <;> simp_all [Kind.join]
    rcases List.mem_cons.mp m with rfl | m
    · exact join_holds he (.inr hv)
    · exact place_holds rest hk j m hv

/-! ### Operators -/

/-- Each expression only has values of its kind, at every row that fits the scope. -/
def Fit (s : Scope) : List Kind → List Fun → Prop
  | [], [] => True
  | k :: ks, f :: fs => (∀ {x v}, s.Holds x → f x = some v → k.Holds v) ∧ Fit s ks fs
  | _, _ => False

theorem Fit.mem {s : Scope} : {ks : List Kind} → {fs : List Fun} → Fit s ks fs → ∀ f ∈ fs,
    ∃ k ∈ ks, ∀ {x v}, s.Holds x → f x = some v → k.Holds v
  | _, [], _, _, m => nomatch m
  | [], _ :: _, h, _, _ => nomatch h
  | _ :: _, _ :: _, h, f, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, .head _, h.1⟩
    · obtain ⟨k, hk, h⟩ := h.2.mem f m
      exact ⟨k, .tail _ hk, h⟩

/-- The operator only has values of the kind that `produced` gives it. -/
def Right (w : Nat) (op : List Fun → Option Fun) : Prop :=
  ∀ s ks k fs f, produced w ks = some k → op fs = some f → Fit s ks fs →
    ∀ x v, s.Holds x → f x = some v → k.Holds v

/-- An operator in the list `signatures`. Its parts have the kind `part`, unless this is
`nothing`. Then they can have any kind. -/
theorem right_of {w : Nat} {op : List Fun → Option Fun} {part value : Kind}
    (sig : signatures.lookup w = some (part, value))
    (gives : ∀ {fs f x v}, (part ≠ .nothing → ∀ g ∈ fs, ∀ u, g x = some u → part.Holds u) →
      op fs = some f → f x = some v → value.Holds v) : Right w op := by
  intro s ks k fs f hk hf fit x v hx hv
  have ne : w ≠ w!"if" ∧ w ≠ w!"when" := by
    constructor <;> rintro rfl <;> exact absurd sig nofun
  unfold produced at hk
  split at hk
  · rw [ite_eq_right ne.1, ite_eq_right ne.2, sig] at hk
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hk
    refine gives (fun hp g m u hu => ?_) hf hv
    obtain ⟨j, hj, holds⟩ := fit.mem g m
    exact place_holds hl hp j hj (holds hx hu)
  · contradiction

/-- `if` and `when` have the value of one of their parts after the condition. -/
theorem right_pick {w : Nat} {op : List Fun → Option Fun} (hw : w = w!"if" ∨ w = w!"when")
    (gives : ∀ {c fs f x v}, op (c :: fs) = some f → f x = some v → ∃ g ∈ fs, g x = some v) :
    Right w op := by
  intro s ks k fs f hk hf fit x v hx hv
  match ks, fs, fit with
  | c :: ks, d :: fs, fit =>
    have hk : ((Kind.join .truth c).bind fun _ => Kind.all .nothing ks) = some k := by
      rcases hw with rfl | rfl <;> exact hk
    obtain ⟨_, -, hk⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨g, m, hg⟩ := gives hf hv
    obtain ⟨j, hj, holds⟩ := fit.2.mem g m
    exact all_holds hk (.inr ⟨j, hj, holds hx hg⟩)

section
variable {k : Kind} {fs : List Fun} {f : Fun} {x : Env} {v : Value}

theorem unary_part {op : Value → Option Value} (hf : unary op fs = some f) (hv : f x = some v) :
    ∃ g ∈ fs, ∃ a, g x = some a ∧ op a = some v := by
  unfold unary at hf
  split at hf
  · cases hf; exact ⟨_, .head _, Option.bind_eq_some_iff.mp hv⟩
  · contradiction

theorem strict_gives {op : Value → Value → Option Value} (h : ∀ {a b v}, op a b = some v → k.Holds v)
    {a b : Option Value} {v : Value} (hv : strict op a b = some v) : k.Holds v := by
  obtain ⟨_, -, hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨_, -, hv⟩ := Option.bind_eq_some_iff.mp hv
  exact h hv

theorem binary_gives {op : Option Value → Option Value → Option Value}
    (h : ∀ {a b v}, op a b = some v → k.Holds v) (hf : binary op fs = some f) (hv : f x = some v) :
    k.Holds v := by
  unfold binary at hf
  split at hf
  · cases hf; exact h hv
  · contradiction

theorem chain_gives {op : Option Value → Option Value → Option Value}
    (h : ∀ {a b v}, op a b = some v → k.Holds v) (hf : chain op fs = some f) (hv : f x = some v) :
    k.Holds v := by
  unfold chain at hf
  split at hf
  · next f g fs =>
    cases hf
    induction fs generalizing f g with
    | nil => exact h hv
    | cons _ _ ih => exact ih _ _ hv
  · contradiction

end

section
attribute [local grind .] number_holds int_holds bit_holds
attribute [local grind =] Option.bind_eq_some_iff Option.map_eq_some_iff

/-- Every operator gives values of the kind that `produced` finds. -/
theorem operators_right {w : Nat} {op} (h : operators.lookup w = some op) : Right w op := by
  have arithmetic {whole exact} {a b v : Value} (h : calculate whole exact a b = some v) :
      Kind.number.Holds v := by unfold calculate at h; grind
  have comparison {whole exact} {a b v : Value} (h : compare whole exact a b = some v) :
      Kind.truth.Holds v := by unfold compare at h; grind
  have disjunction {a b v} (h : either a b = some v) : Kind.truth.Holds v := by
    unfold either at h; grind
  have all : ∀ p ∈ operators, Right p.1 p.2 := by
    simp only [operators, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨right_of rfl fun _ => chain_gives (strict_gives arithmetic),
      right_of rfl fun _ => chain_gives (strict_gives arithmetic),
      right_of rfl fun _ => binary_gives (strict_gives arithmetic),
      right_of rfl fun _ => binary_gives (strict_gives fun h => by unfold divide at h; grind),
      right_of rfl fun _ => binary_gives (strict_gives fun h => by unfold modulo at h; grind),
      right_of rfl fun _ => binary_gives (strict_gives fun h => by unfold power at h; split at h <;> grind),
      right_of rfl fun _ => binary_gives (strict_gives arithmetic),
      right_of rfl fun _ => binary_gives (strict_gives arithmetic),
      right_of rfl fun parts hf hv => ?_, right_of rfl fun parts hf hv => ?_,
      right_of rfl fun _ hf hv => ?_,
      right_of rfl fun _ => binary_gives (strict_gives fun h => by grind),
      right_of rfl fun _ => binary_gives (strict_gives fun h => by grind),
      right_of rfl fun _ => binary_gives (strict_gives comparison),
      right_of rfl fun _ => binary_gives (strict_gives comparison),
      right_of rfl fun _ => binary_gives (strict_gives comparison),
      right_of rfl fun _ => binary_gives (strict_gives comparison),
      right_of rfl fun _ hf hv => ?_, right_of rfl fun _ hf hv => ?_,
      right_of rfl fun _ => chain_gives fun h => by unfold both at h; grind,
      right_of rfl fun _ => chain_gives disjunction, right_of rfl fun _ => binary_gives disjunction,
      right_pick (.inl rfl) fun hf hv => ?_, right_pick (.inr rfl) fun hf hv => ?_⟩
    · obtain ⟨g, m, a, ha, hv⟩ := unary_part hf hv
      have := parts nofun g m a ha
      unfold negate at hv
      grind [Kind.Holds, Value.kind, Value.Plain, Rat.neg_den]
    · obtain ⟨g, m, a, ha, hv⟩ := unary_part hf hv
      have := parts nofun g m a ha
      unfold absolute at hv
      grind [Rat.abs, Kind.Holds, Value.kind, Value.Plain, Rat.neg_den]
    · obtain ⟨_, _, a, -, hv⟩ := unary_part hf hv
      unfold floor at hv; grind
    · unfold distinct at hf; grind
    · obtain ⟨_, _, a, -, hv⟩ := unary_part hf hv
      unfold opposite at hv; grind
    · unfold select at hf
      split at hf <;> cases hf
      next he =>
      cases he
      dsimp only at hv
      split at hv
      · exact ⟨_, .head _, hv⟩
      · exact ⟨_, .tail _ (.head _), hv⟩
      · contradiction
    · unfold guard at hf
      split at hf <;> cases hf
      next he =>
      cases he
      dsimp only at hv
      split at hv
      · exact ⟨_, .head _, hv⟩
      · contradiction
  exact all _ (of_lookup h)
end

/-! ### Families and questions about other unknowns -/

/-- A family gives numbers. -/
theorem results_hold {read : Items → Option Reading.Values} {xs : Items} {vs : Env → Option (List Value)}
    (h : results read xs = some vs) {x : Env} {us : List Value} (hu : vs x = some us) {v : Value}
    (m : v ∈ us) : Kind.number.Holds v := by
  unfold results at h
  split at h
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
    cases hu
    obtain ⟨p, -, hp⟩ := List.mem_filterMap.mp m
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hp
    exact number_holds _
  · cases h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hu
    obtain ⟨p, -, hp⟩ := List.mem_filterMap.mp m
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hp
    exact number_holds _

theorem only_mem {us : List Value} {v : Value} (h : only us = some v) : v ∈ us := by
  unfold only at h
  split at h
  · contradiction
  · split at h
    · cases h; exact .head _
    · contradiction

theorem the_spec {p : Value → Prop} {v : Value} (h : the p = some v) : p v := by
  unfold the at h
  split at h
  · next e => cases h; exact e.choose_spec.1
  · contradiction

/-! ### Answers to questions of the dictionary -/

/-- The kind of the answers to a request, if they can stand in an expression. -/
def wanted : Request → Option Kind
  | .count | .min _ | .max _ => some .number
  | .prove _ => some .truth
  | .classify => some .label
  | _ => none

/-- Every answer to the question has the kind that its request announces, and its only form. -/
def Suits (a : Request) (r : Reference) : Prop :=
  ∀ (k : Kind) (p : r.row → Prop) (v : Value), wanted a = some k →
    Answers p r.meaning.question v → k.Holds v

theorem Number.holds {C : Type} {i : LE C} {c : C} {v : Value} (h : Number C i c v) :
    Kind.number.Holds v := by
  cases h with
  | int => exact int_holds _
  | rational => exact number_holds _

theorem label_holds (s : Ask.Shape) : Kind.label.Holds (.word (label s)) := by
  cases s <;> exact ⟨by decide +kernel, trivial⟩

theorem asked_suits {X C : Type} [LE C] [Reverse C] {scope : Option (X → Prop)} {rule : X → Prop}
    {shape : Question X Ask.Shape} {cost : Data → Option (X → C)}
    {claim : Data → Option (X → Prop)}
    (classes : ∀ {p v}, Answers p shape v → ∃ s, v = .word (label s)) : (a : Request) →
    {r : Reference} → Reading.asked scope rule shape cost claim a = some r → Suits a r
  | .one, _, _ | .unique, _, _ | .all, _, _ => fun _ _ _ h => nomatch h
  | .count, _, h => by
    cases h
    rintro _ _ _ ⟨⟩ ⟨_, -, rfl⟩
    exact int_holds _
  | .classify, _, h => by
    cases h
    rintro _ _ _ ⟨⟩ h
    obtain ⟨s, rfl⟩ := classes h
    exact label_holds s
  | .min c, _, h => by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
    rintro _ _ _ ⟨⟩ ⟨_, -, h⟩
    exact h.holds
  | .max c, _, h => by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
    rintro _ _ _ ⟨⟩ ⟨_, -, h⟩
    exact h.holds
  | .prove c, _, h => by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
    rintro _ _ _ ⟨⟩ ⟨_, -, rfl⟩
    exact bit_holds _

theorem classes_of {X : Type} {p : X → Prop} {v : Value} {shape : Question X Ask.Shape}
    (h : (∃ _ : X = Int, HEq shape (.classifyInt : Question Int Ask.Shape)) ∨ shape = .classify ∨
      shape = .classifySize) (a : Answers p shape v) : ∃ s, v = .word (label s) := by
  rcases h with ⟨rfl, ⟨⟩⟩ | rfl | rfl <;> obtain ⟨s, -, rfl⟩ := a <;> exact ⟨s, rfl⟩

theorem family_suits {w : Nat} {read} {q : Statement} {r : Reference}
    (h : (@Topic.family ⟨[]⟩ w read).read q = some r) : Suits q.request r := by
  unfold Topic.family at h
  dsimp only at h
  split at h
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact asked_suits (classes_of (.inr (.inl rfl))) _ h
  · contradiction

theorem rows_suits {X : Type} {scope : Option (X → Prop)} {shape : Question X Ask.Shape}
    {names rule} (classes : shape = .classify ∨ shape = .classifySize) {a : Request}
    {r : Reference} (h : @Reading.rowsOf ⟨[]⟩ X scope shape names rule a = some r) :
    Suits a r := by
  unfold Reading.rowsOf at h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  exact asked_suits (classes_of (.inr classes)) _ h

/-- An answer to a question of the dictionary has the kind that its request announces. -/
theorem meaning_suits {q : Statement} {r : Reference} (h : @Problema.meaning ⟨[]⟩ q = some r) :
    Suits q.request r := by
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  have all : ∀ t ∈ @dictionary ⟨[]⟩, ∀ q r, t.read q = some r → Suits q.request r := by
    simp only [dictionary, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q r h
      dsimp only [Topic.integer, Reading.integer] at h
      split at h
      · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
        exact asked_suits (classes_of (.inl ⟨rfl, .rfl⟩)) _ h
      · contradiction
    · intro q r h
      dsimp only [Topic.ratio, Reading.ratio] at h
      split at h
      · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
        exact asked_suits (classes_of (.inr (.inr rfl))) _ h
      · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
        exact asked_suits (classes_of (.inr (.inr rfl))) _ h
      · contradiction
    · intro q r h
      dsimp only [Topic.domains, Reading.domains] at h
      split at h
      · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · exact rows_suits (.inl rfl) h
        · contradiction
      · contradiction
    · intro q r h
      dsimp only [Topic.integers, Reading.integers] at h
      split at h
      · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · exact rows_suits (.inr rfl) h
        · contradiction
      · contradiction
    · intro q r h
      dsimp only [Topic.booleans, Reading.booleans] at h
      split at h
      · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
          exact asked_suits (classes_of (.inr (.inr rfl))) _ h
        · contradiction
      · contradiction
    · intro q r h
      dsimp only [Topic.sets, Reading.sets] at h
      split at h
      · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
          exact asked_suits (classes_of (.inr (.inr rfl))) _ h
        · contradiction
      · contradiction
    · and_intros <;> exact fun _ _ h => family_suits h
  exact all t (List.mem_of_find?_eq_some ht) q r h

theorem pointIn_get {r : Env} {n : Nat} : (fs : Fields) → {gs : Fields} → pointIn r fs = some gs →
    gs.get n = (fs.get n).bind (point r)
  | .nil, _, h => by cases h; rfl
  | .cons m x fs, gs, h => by
    rw [pointIn] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨gs, hg, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Fields.get, Fields.get]
    split
    · exact hy.symm
    · exact pointIn_get fs hg

/-- What a question asks for does not depend on the names around it. -/
theorem replied_kind {fs gs : Fields} {r : Env} (hg : pointIn r fs = some gs) {q : Statement}
    (hq : Statement.ofJson (.object gs) = some q) {k : Kind} (hk : replied fs = some k) :
    wanted q.request = some k := by
  rw [Statement.ofJson] at hq
  obtain ⟨_, -, hq⟩ := Option.bind_eq_some_iff.mp hq
  obtain ⟨⟨_, _, _⟩, -, hq⟩ := Option.bind_eq_some_iff.mp hq
  obtain ⟨⟨a, n⟩, ha, hq⟩ := Option.bind_eq_some_iff.mp hq
  dsimp only at hq
  split at hq
  · cases hq
    dsimp only
    unfold Statement.requestOf at ha
    unfold replied at hk
    split at hk
    · next w hw =>
      have get := pointIn_get (n := w!"ask") fs hg
      rw [hw, Option.bind_some] at get
      have plain {u : Nat} (h : pointer u = none) : point r (.word u) = some (.word u) := by
        rw [point, h]
      split at hk
      · next hw =>
        cases hk
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hw
        rcases hw with (rfl | rfl) | rfl <;> rw [plain (by decide)] at get <;> rw [get] at ha
        · cases ha; rfl
        · change (match gs.get w!"cost" with
            | some c => some (Request.min c, 2)
            | none => some (Request.min Statement.x, 1)) = some (a, n) at ha
          split at ha <;> cases ha <;> rfl
        · change (match gs.get w!"cost" with
            | some c => some (Request.max c, 2)
            | none => some (Request.max Statement.x, 1)) = some (a, n) at ha
          split at ha <;> cases ha <;> rfl
      · split at hk
        · next hw =>
          cases hk
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hw
          rcases hw with rfl | rfl <;> rw [plain (by decide)] at get <;> rw [get] at ha <;>
            obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.mp ha <;> cases e <;> rfl
        · split at hk
          · next hw =>
            cases hk
            subst hw
            rw [plain (by decide)] at get
            rw [get] at ha
            cases ha
            rfl
          · contradiction
    · contradiction
  · contradiction

/-- The value of `["answer", {…}]`. -/
theorem reply_holds {fs : Fields} {k : Kind} (hk : replied fs = some k) {x : Env} {v : Value}
    (hv : reply fs x = some v) : k.Holds v := by
  obtain ⟨q, hq, hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨gs, hg, hq⟩ := Option.bind_eq_some_iff.mp hq
  obtain ⟨r, hr, a⟩ := the_spec hv
  exact meaning_suits hr _ _ _ (replied_kind hg hq hk) a

/-- The answer to an inner question, if the names fit the inner scope `t` at each of its rows. -/
theorem ask_holds {w : Nat} {row : Env → Env → Prop} {fs : List Fun} {ks : List Kind} {f : Fun}
    {k : Kind} {t : Scope} {x : Env} (hf : ask w row fs = some f) (hk : answered w ks = some k)
    (fit : Fit t ks fs) (rows : ∀ y, row (y ++ x) y → t.Holds (y ++ x)) {v : Value}
    (hv : f x = some v) : k.Holds v := by
  unfold ask at hf
  split at hf
  · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hf
    match ks, fit with
    | [c], _ =>
      obtain ⟨_, -, hk⟩ := Option.bind_eq_some_iff.mp hk
      have m := of_lookup hg
      simp only [counting, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
      rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hk
        obtain ⟨_, -, rfl⟩ := the_spec hv
        exact int_holds _
      · cases hk; cases hv; exact bit_holds _
  · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hf
    match ks, fit with
    | [c, j], fit =>
      obtain ⟨_, -, hk⟩ := Option.bind_eq_some_iff.mp hk
      have m := of_lookup hg
      simp only [observing, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
      rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨_, -, h⟩ := the_spec hv
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
        exact join_holds hk (.inl (number_holds _))
      · obtain ⟨_, -, h⟩ := the_spec hv
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
        exact join_holds hk (.inl (number_holds _))
      · obtain ⟨_, rfl, -⟩ := the_spec hv
        exact join_holds hk (.inl (number_holds _))
      · obtain ⟨_, rfl, -⟩ := the_spec hv
        exact join_holds hk (.inl (number_holds _))
      · cases hk
        obtain ⟨y, hy, -, he⟩ := the_spec hv
        exact fit.2.1 (rows y hy.1) he
      · cases hv
        exact join_holds hk (.inl (bit_holds _))
  · contradiction

/-! ### The order of the names -/

/-- `v` has the kind of the entry as soon as the values that it needs have theirs. -/
def Entry.Holds (e : Entry) (x : Env) (v : Value) : Prop :=
  ∀ s k, e.kind s = some k → (∀ n ∈ e.needs, ∀ j u, s.known.lookup n = some j →
    x.lookup n = some u → j.Holds u) → k.Holds v

theorem mem_rest {c e : Entry} {es : List Entry} (he : e ∈ es) (ne : e.name ≠ c.name) :
    e ∈ es.filter fun f => !Nat.beq f.name c.name :=
  List.mem_filter.mpr ⟨he, by rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]; exact ne⟩

/-- `enter` takes a name only when it knows all that the values of the name need. So there is
no circle: each value has the kind that `enter` finds, and in the end every name is known. -/
theorem enter_holds {x : Env} : (n : Nat) → {es : List Entry} → {s t : Scope} →
    s.enter n es = some t → (∀ e ∈ es, ∃ v, x.lookup e.name = some v ∧ e.Holds x v) →
    (∀ m k v, (∀ e ∈ es, e.name ≠ m) → s.known.lookup m = some k → x.lookup m = some v →
      k.Holds v) →
    t.Holds x ∧ ∀ m, (s.known.lookup m).isSome ∨ (∃ e ∈ es, e.name = m) → (t.known.lookup m).isSome
  | n, [], _, _, h, _, rest => by
    rw [Scope.enter] at h
    cases h
    exact ⟨fun m k v => rest m k v nofun, fun m hm => hm.resolve_right (by simp)⟩
  | n + 1, e :: es, s, t, h, all, rest => by
    rw [Scope.enter] at h
    · obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.mp h
      have free := List.find?_some hc
      rw [List.all_eq_true] at free
      have ⟨holds, known⟩ := enter_holds n h (fun e he => all e (List.mem_filter.mp he).1)
        fun m j v no hj hv => by
          by_cases eq : m = c.name
          · subst eq
            rw [List.lookup_cons_self] at hj
            cases hj
            obtain ⟨u, hu, holds⟩ := all c (List.mem_of_find?_eq_some hc)
            cases hu.symm.trans hv
            refine holds s k hk fun n hn j u hj hu => rest n j u (fun e he eq => ?_) hj hu
            have := free e he
            simp [eq, hn] at this
          · rw [List.lookup, beq_false_of_ne eq] at hj
            exact rest m j v (fun e he eq' => no e (mem_rest he (eq' ▸ eq)) eq') hj hv
      refine ⟨holds, fun m hm => known m ?_⟩
      by_cases eq : m = c.name
      · subst eq; exact .inl (by simp)
      · rcases hm with hm | ⟨e, he, rfl⟩
        · exact .inl (by rw [List.lookup, beq_false_of_ne eq]; exact hm)
        · exact .inr ⟨e, mem_rest he eq, rfl⟩
    · nofun

/-- The names of a question or of an inner question, each with a value `y`, among the names
around them. -/
theorem open_holds {ds : Fields} {s t : Scope} {x y : Env} (ho : s.open (entries ds) = some t)
    (hs : s.Holds x) (names : named y = Fields.names ds)
    (all : ∀ e ∈ entries ds, ∃ v, y.lookup e.name = some v ∧ e.Holds (y ++ x) v) :
    t.Holds (y ++ x) ∧ ∀ n ∈ Fields.names ds, (t.known.lookup n).isSome := by
  unfold Scope.open at ho
  dsimp only at ho
  split at ho
  · refine (enter_holds _ ho (fun e he => ?_) fun m k v no hk hv => ?_).imp id fun known n hn => ?_
    · obtain ⟨v, hv, holds⟩ := all e he
      exact ⟨v, by rw [List.lookup_append, hv]; rfl, holds⟩
    · rw [List.lookup_append, lookup_none] at hv
      · exact hs m k v hk hv
      · rw [names, ← entries_names]
        intro hm
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        exact no e he rfl
    · rw [← entries_names] at hn
      exact known n (.inr (List.mem_map.mp hn))
  · contradiction

theorem inner_open {s t : Scope} {es : List Entry} (h : s.inner es = some t) :
    s.open es = some t := by
  unfold Scope.inner at h
  split at h
  · contradiction
  · exact h

theorem open_nodup {ds : Fields} {s t : Scope} (h : s.open (entries ds) = some t) :
    (Fields.names ds).Nodup := by
  unfold Scope.open at h
  dsimp only at h
  split at h
  · next new =>
    rw [entries_names, Scope.new, Bool.and_eq_true] at new
    exact distinct_nodup new.1
  · contradiction

/-! ### Expressions and domains -/

variable {library : List Family}

/-- The operations whose first argument does not declare names. -/
theorem plain_holds {w : Nat} (y : Data) {xs : Items} {s : Scope} {k : Kind} {f : Fun}
    (hk : kindOf w (.cons y xs) s = some k) (hf : operation library w (.cons y xs) = some f)
    (hy : ∀ ds, y ≠ .object ds)
    (one : ∀ {k f}, kind y s = some k → term library y = some f →
      ∀ {x v}, s.Holds x → f x = some v → k.Holds v)
    (many : ∀ {ks fs}, kinds xs s = some ks → terms library xs = some fs → Fit s ks fs)
    {x : Env} {v : Value} (hx : s.Holds x) (hv : f x = some v) : k.Holds v := by
  rw [kindOf.eq_def] at hk
  rw [operation.eq_def] at hf
  split at hk
  · contradiction
  · next he => cases he; exact absurd rfl (hy _)
  next he =>
  cases he
  split at hf
  · contradiction
  · next he => cases he; exact absurd rfl (hy _)
  next he =>
  cases he
  split at hf
  · next hw =>
    rw [ite_eq_left hw] at hk
    split at hf
    · obtain ⟨_, -, hf⟩ := Option.bind_eq_some_iff.mp hf
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hf
      obtain ⟨_, -, hk⟩ := Option.bind_eq_some_iff.mp hk
      obtain ⟨_, -, hk⟩ := Option.bind_eq_some_iff.mp hk
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hv
      split at hk
      · cases hk; exact bit_holds _
      · contradiction
    · contradiction
  · next hw =>
    rw [ite_eq_right hw] at hk
    split at hf
    · next op ho =>
      rw [ho, ite_eq_left (by rfl)] at hk
      obtain ⟨g, hg, hf⟩ := Option.bind_eq_some_iff.mp hf
      obtain ⟨gs, hgs, hf⟩ := Option.bind_eq_some_iff.mp hf
      obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.mp hk
      obtain ⟨js, hjs, hk⟩ := Option.bind_eq_some_iff.mp hk
      exact operators_right ho _ _ _ _ _ hk hf ⟨one hj hg, many hjs hgs⟩ _ _ hx hv
    · next ho =>
      rw [ho, ite_eq_right (by simp)] at hk
      obtain ⟨F, -, hf⟩ := Option.bind_eq_some_iff.mp hf
      obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hf
      obtain ⟨us, hu, hv⟩ := Option.bind_eq_some_iff.mp hv
      split at hk
      · cases hk; exact results_hold hvs hu (only_mem hv)
      · contradiction

mutual
/-- The values of an expression have the kind that `kind` finds for it, and their only form. The
names that the scope knows have values of their kinds, or no value. -/
theorem term_holds : (d : Data) → {s : Scope} → {k : Kind} → {f : Fun} → kind d s = some k →
    term library d = some f → ∀ {x v}, s.Holds x → f x = some v → k.Holds v
  | .int _, _, _, _, hk, hf, _, _, _, hv => by
    rw [kind] at hk; rw [term] at hf; cases hk; cases hf; cases hv; exact int_holds _
  | .bool _, _, _, _, hk, hf, _, _, _, hv => by
    rw [kind] at hk; rw [term] at hf; cases hk; cases hf; cases hv; exact bit_holds _
  | .word _, _, _, _, hk, hf, _, _, _, hv => by
    rw [kind] at hk; rw [term] at hf; cases hf; cases hv; exact ⟨hk, trivial⟩
  | .object _, _, _, _, _, hf, _, _, _, _ => by rw [term] at hf; contradiction
  | .list .nil, _, _, _, _, hf, _, _, _, _ => by rw [term] at hf; contradiction
  | .list (.cons (.word w) xs), _, _, _, hk, hf, _, _, hx, hv => by
    rw [kind.eq_def] at hk
    rw [term] at hf
    dsimp only at hk
    split at hf
    · next hw =>
      rw [ite_eq_left hw] at hk
      unfold unknown at hf
      split at hf
      · cases hf; exact hx _ _ _ hk hv
      · contradiction
    · next hw =>
      rw [ite_eq_right hw] at hk
      exact operation_holds w xs hk hf hx hv
  | .list (.cons (.int _) _), _, _, _, _, hf, _, _, _, _ => by simp [term] at hf
  | .list (.cons (.bool _) _), _, _, _, _, hf, _, _, _, _ => by simp [term] at hf
  | .list (.cons (.list _) _), _, _, _, _, hf, _, _, _, _ => by simp [term] at hf
  | .list (.cons (.object _) _), _, _, _, _, hf, _, _, _, _ => by simp [term] at hf

/-- The same for inner questions, tables, operators and families. -/
theorem operation_holds (w : Nat) : (xs : Items) → {s : Scope} → {k : Kind} → {f : Fun} →
    kindOf w xs s = some k → operation library w xs = some f →
    ∀ {x v}, s.Holds x → f x = some v → k.Holds v
  | .nil, _, _, _, _, hf, _, _, _, _ => by rw [operation] at hf; contradiction
  | .cons (.object ds) xs, _, _, _, hk, hf, _, _, hx, hv => by
    rw [kindOf.eq_def] at hk
    rw [operation.eq_def] at hf
    dsimp only at hk hf
    split at hf
    · next hw =>
      rw [ite_eq_left hw] at hk
      split at hf
      · cases hf
        dsimp only at hk
        split at hk
        · exact reply_holds hk hv
        · contradiction
      · contradiction
    · next hw =>
      rw [ite_eq_right hw] at hk
      obtain ⟨t, ht, hk⟩ := Option.bind_eq_some_iff.mp hk
      replace ht := inner_open ht
      obtain ⟨ks, hks, hk⟩ := Option.bind_eq_some_iff.mp hk
      obtain ⟨row, hr, hf⟩ := Option.bind_eq_some_iff.mp hf
      obtain ⟨fs, hfs, hf⟩ := Option.bind_eq_some_iff.mp hf
      refine ask_holds hf hk (terms_fit xs hks hfs) (fun y hy => ?_) hv
      obtain ⟨names, all⟩ := frame_holds ds hr (open_nodup ht) hy
      exact (open_holds ht hx names all).1
  | .cons (.word a) xs, _, _, _, hk, hf, _, _, hx, hv =>
    plain_holds (.word a) hk hf nofun (term_holds _) (terms_fit xs) hx hv
  | .cons (.int a) xs, _, _, _, hk, hf, _, _, hx, hv =>
    plain_holds (.int a) hk hf nofun (term_holds _) (terms_fit xs) hx hv
  | .cons (.bool a) xs, _, _, _, hk, hf, _, _, hx, hv =>
    plain_holds (.bool a) hk hf nofun (term_holds _) (terms_fit xs) hx hv
  | .cons (.list es) xs, _, _, _, hk, hf, _, _, hx, hv =>
    plain_holds (.list es) hk hf nofun (term_holds _) (terms_fit xs) hx hv

/-- The same for several expressions. -/
theorem terms_fit : (xs : Items) → {s : Scope} → {ks : List Kind} → {fs : List Fun} →
    kinds xs s = some ks → terms library xs = some fs → Fit s ks fs
  | .nil, _, _, _, hk, hf => by rw [kinds] at hk; rw [terms] at hf; cases hk; cases hf; trivial
  | .cons d xs, _, _, _, hk, hf => by
    rw [kinds] at hk
    rw [terms] at hf
    obtain ⟨_, k, hk⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨_, ks, rfl⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨_, f, hf⟩ := Option.bind_eq_some_iff.mp hf
    obtain ⟨_, fs, rfl⟩ := Option.map_eq_some_iff.mp hf
    exact ⟨term_holds d k f, terms_fit xs ks fs⟩

/-- The same for the values in a domain. -/
theorem domain_holds : (d : Data) → {s : Scope} → {k : Kind} → {D : Env → Value → Prop} →
    valued d s = some k → domain library d = some D →
    ∀ {x v}, s.Holds x → D x v → k.Holds v
  | .word w, _, _, _, hk, hf, _, _, _, hv => by
    rw [valued] at hk
    rw [domain] at hf
    cases hk
    split at hf
    · cases hf; obtain ⟨_, rfl⟩ := hv; exact int_holds _
    · split at hf
      · cases hf; obtain ⟨_, rfl⟩ := hv; exact number_holds _
      · contradiction
  | .list xs, _, _, _, hk, hf, _, _, hx, hv => by
    rw [valued] at hk
    rw [domain] at hf
    obtain ⟨ks, hks, hk⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨fs, hfs, rfl⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨f, m, hv⟩ := hv
    obtain ⟨j, hj, holds⟩ := (terms_fit xs hks hfs).mem f m
    exact all_holds hk (.inr ⟨j, hj, holds hx hv⟩)
  | .object (.cons n (.list xs) .nil), _, _, _, hk, hf, _, _, _, hv => by
    rw [valued] at hk
    rw [domain] at hf
    split at hf
    · next hn =>
      rw [ite_eq_left hn] at hk
      obtain ⟨_, -, hk⟩ := Option.bind_eq_some_iff.mp hk
      obtain ⟨_, -, hf⟩ := Option.bind_eq_some_iff.mp hf
      split at hf
      · cases hf
        obtain ⟨_, _, _, rfl, -⟩ := hv
        exact all_holds hk (.inl (int_holds _))
      · contradiction
    · next hn =>
      rw [ite_eq_right hn] at hk
      split at hf
      · obtain ⟨⟨F, ys⟩, -, hf⟩ := Option.bind_eq_some_iff.mp hf
        obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hf
        obtain ⟨us, hu, hv⟩ := hv
        split at hk
        · cases hk; exact results_hold hvs hu hv
        · contradiction
      · contradiction
  | .int _, _, _, _, _, hf, _, _, _, _ => by simp [domain] at hf
  | .bool _, _, _, _, _, hf, _, _, _, _ => by simp [domain] at hf
  | .object .nil, _, _, _, _, hf, _, _, _, _ => by simp [domain] at hf
  | .object (.cons _ (.word _) _), _, _, _, _, hf, _, _, _, _ => by simp [domain] at hf
  | .object (.cons _ (.int _) _), _, _, _, _, hf, _, _, _, _ => by simp [domain] at hf
  | .object (.cons _ (.bool _) _), _, _, _, _, hf, _, _, _, _ => by simp [domain] at hf
  | .object (.cons _ (.object _) _), _, _, _, _, hf, _, _, _, _ => by simp [domain] at hf
  | .object (.cons _ (.list _) (.cons _ _ _)), _, _, _, _, hf, _, _, _, _ => by simp [domain] at hf

/-- A row has a value for each name. It has the kind of the name's domain if the values that
the domain mentions have theirs. -/
theorem frame_holds : (ds : Fields) → {row : Env → Env → Prop} → frame library ds = some row →
    (Fields.names ds).Nodup → ∀ {r x}, row r x → named x = Fields.names ds ∧
      ∀ e ∈ entries ds, ∃ v, x.lookup e.name = some v ∧ e.Holds r v
  | .nil, _, h, _, _, _, hx => by
    rw [frame] at h
    cases h
    cases hx
    exact ⟨rfl, by rw [entries]; nofun⟩
  | .cons n d ds, _, h, nd, r, x, hx => by
    rw [frame] at h
    obtain ⟨D, hD, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨row, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨v, y, rfl, hv, hy⟩ := hx
    have nd := List.nodup_cons.mp nd
    obtain ⟨names, all⟩ := frame_holds ds hr nd.2 hy
    refine ⟨congrArg (n :: ·) names, fun e he => ?_⟩
    rw [entries] at he
    rcases List.mem_cons.mp he with rfl | he
    · refine ⟨v, List.lookup_cons_self, fun s k hk needs => ?_⟩
      have same : D r = D (arrange (mentions d) r) := domain_agree d hD fun m hm => by
        rw [lookup_arrange, ite_eq_left hm]
      refine domain_holds d hk hD (fun m j u hj hu => ?_) (same ▸ hv)
      rw [lookup_arrange] at hu
      split at hu
      · next hm => exact needs m hm j u hj hu
      · contradiction
    · obtain ⟨u, hu, holds⟩ := all e he
      refine ⟨u, ?_, holds⟩
      have ne : e.name ≠ n := fun eq =>
        nd.1 (eq ▸ entries_names ds ▸ List.mem_map_of_mem he)
      rw [List.lookup, beq_false_of_ne ne]
      exact hu
end

/-! ### Whole questions -/

/-- A condition is true, false or undefined. -/
theorem condition_decided {d : Data} {s : Scope} (ok : Kind.truth.is (kind d s) = true) {f : Fun}
    (hf : term library d = some f) {x : Env} (hx : s.Holds x) :
    f x = none ∨ ∃ b, f x = some (.bit b) := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨k, hk, hl⟩ := Option.bind_eq_some_iff.mp hl
  cases hv : f x with
  | none => exact .inl rfl
  | some v =>
    have hl : Kind.all .truth [k] = some l := by rw [Kind.all, hl]; rfl
    obtain ⟨b, rfl⟩ := (place_holds hl nofun k (.head _) (term_holds d hk hf hx hv)).truth
    exact .inr ⟨b, rfl⟩

/-- A cost and its parts, in one form for a number and for a tuple. -/
theorem cost_parts {c : Data} {s : Scope} (ok : suits s (.min c) = true)
    {g : Env → Option (List Rat)} (hg : cost library c = some g) :
    ∃ ks l fs, kinds (costs c) s = some ks ∧ Kind.all .number ks = some l ∧
      terms library (costs c) = some fs ∧
      g = fun r => (values fs r).bind fun vs => vs.mapM Value.rational := by
  unfold cost at hg
  unfold suits at ok
  dsimp only at ok
  split at hg
  · obtain ⟨fs, hf, rfl⟩ := Option.map_eq_some_iff.mp hg
    split at ok
    · next he =>
      cases he
      split at ok
      · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp ok
        obtain ⟨ks, hks, hl⟩ := Option.bind_eq_some_iff.mp hl
        exact ⟨ks, l, fs, hks, hl, hf, rfl⟩
      · contradiction
    · next no => exact (no _ rfl).elim
  · next no =>
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hg
    split at ok
    · exact (no _ rfl).elim
    · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp ok
      obtain ⟨k, hk, hl⟩ := Option.bind_eq_some_iff.mp hl
      rw [costs.eq_2 c no]
      exact ⟨[k], l, [f], by rw [kinds, hk]; rfl, by rw [Kind.all, hl]; rfl, by rw [terms, hf]; rfl, rfl⟩

/-- The numbers of several expressions are undefined only if one of them is. -/
theorem numbers_undefined {x : Env} : {fs : List Fun} →
    (∀ f ∈ fs, ∀ v, f x = some v → ∃ q, v = .number q) →
    (((values fs x).bind fun vs => vs.mapM Value.rational) = none ↔ ∃ f ∈ fs, f x = none)
  | [], _ => by simp [values]
  | f :: fs, h => by
    have ih := numbers_undefined fun g m => h g (.tail _ m)
    cases hv : f x with
    | none => simp [values, hv]
    | some v =>
      obtain ⟨q, rfl⟩ := h f (.head _) v hv
      cases hs : values fs x with
      | none => simp_all [values]
      | some vs =>
        rw [hs, Option.bind_some, Option.eq_none_iff_forall_ne_some] at ih
        simpa [values, hv, hs, rational_number] using ih

section
variable {ds : Fields} {rule : Data} {a : Request} {m : Meaning Env (Reply a)} {x : Env}

theorem request_scope {scope rule : Env → Prop} : (a : Request) → {m : Meaning Env (Reply a)} →
    request library scope rule a = some m → m.inScope x → scope x
  | .one, _, h, hx | .unique, _, h, hx | .all, _, h, hx | .count, _, h, hx
  | .classify, _, h, hx => by cases h; exact hx
  | .min _, _, h, hx | .max _, _, h, hx | .prove _, _, h, hx => by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; exact hx

/-- What the check finds, and the parts of what the question means. -/
theorem checked (h : meaning library ⟨.named ds, rule, a⟩ = some m) (hx : m.inScope x) :
    ∃ s f scope holds, Scope.open ⟨[], []⟩ (entries ds) = some s ∧
      s.Holds x ∧ named x = Fields.names ds ∧ (∀ n ∈ Fields.names ds, (s.known.lookup n).isSome) ∧
      Kind.truth.is (kind rule s) = true ∧ suits s a = true ∧ term library rule = some f ∧
      request library scope holds a = some m := by
  unfold meaning at h
  dsimp only at h
  split at h
  · next ok =>
    have ok := ok.1
    unfold declared at ok
    split at ok
    · next s hs =>
      rw [Bool.and_eq_true] at ok
      obtain ⟨row, hr, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
      have hx : row x x := request_scope (scope := fun x => row x x) a h hx
      have ⟨names, all⟩ := frame_holds ds hr (open_nodup hs) hx
      have fits := open_holds (x := []) hs (fun _ _ _ hk => by cases hk) names
      rw [List.append_nil] at fits
      have ⟨fits, known⟩ := fits all
      exact ⟨s, f, _, _, hs, fits, names, known, ok.1, ok.2, hf, h⟩
    · contradiction
  · contradiction

/-! ### What is true at every row in scope -/

/-- Every name of a question has a value at each row in scope. The value has the kind that the
check finds for the name, and a number stands in its only form. -/
theorem names_fit (h : meaning library ⟨.named ds, rule, a⟩ = some m) (hx : m.inScope x) :
    ∃ s, Scope.open ⟨[], []⟩ (entries ds) = some s ∧ ∀ n ∈ Fields.names ds, ∃ k v,
      s.known.lookup n = some k ∧ x.lookup n = some v ∧ k.Holds v := by
  obtain ⟨s, _, _, _, hs, fits, names, known, -⟩ := checked h hx
  refine ⟨s, hs, fun n hn => ?_⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (known n hn)
  obtain ⟨v, hv⟩ := lookup_some (names ▸ hn)
  exact ⟨k, v, hk, hv, fits n k v hk hv⟩

/-- The rule is true, false or undefined at each row in scope. It is never a number or a label. -/
theorem rule_decided (h : meaning library ⟨.named ds, rule, a⟩ = some m) (hx : m.inScope x) :
    ∃ f, term library rule = some f ∧ (f x = none ∨ ∃ b, f x = some (.bit b)) := by
  obtain ⟨s, f, _, _, -, fits, -, -, ok, -, hf, -⟩ := checked h hx
  exact ⟨f, hf, condition_decided ok hf fits⟩

/-- The same for the claim in a question that asks for a proof. -/
theorem claim_decided {c : Data} {m : Meaning Env (Reply (.prove c))}
    (h : meaning library ⟨.named ds, rule, .prove c⟩ = some m) (hx : m.inScope x) :
    ∃ f, term library c = some f ∧ (f x = none ∨ ∃ b, f x = some (.bit b)) := by
  obtain ⟨s, _, _, _, -, fits, -, -, -, ok, -, h⟩ := checked h hx
  obtain ⟨f, hf, -⟩ := Option.map_eq_some_iff.mp h
  exact ⟨f, hf, condition_decided ok hf fits⟩

/-- Each part of a cost is a number where it is defined. So a cost is undefined only where one
of its parts is undefined. -/
theorem cost_defined {c : Data} (ha : a = .min c ∨ a = .max c)
    (h : meaning library ⟨.named ds, rule, a⟩ = some m) (hx : m.inScope x) :
    ∃ fs g, terms library (costs c) = some fs ∧ cost library c = some g ∧
      (∀ f ∈ fs, ∀ v, f x = some v → ∃ q, v = .number q) ∧
      (g x = none ↔ ∃ f ∈ fs, f x = none) := by
  obtain ⟨s, _, _, _, -, fits, -, -, -, ok, -, h⟩ := checked h hx
  have ok : suits s (.min c) = true := by rcases ha with rfl | rfl <;> exact ok
  have ⟨g, hg⟩ : ∃ g, cost library c = some g := by
    rcases ha with rfl | rfl <;> exact (Option.map_eq_some_iff.mp h).imp fun _ => And.left
  obtain ⟨ks, l, fs, hks, hl, hfs, rfl⟩ := cost_parts ok hg
  have numbers : ∀ f ∈ fs, ∀ v, f x = some v → ∃ q, v = .number q := fun f m v hv => by
    obtain ⟨k, hk, holds⟩ := (terms_fit _ hks hfs).mem f m
    exact (place_holds hl nofun k hk (holds fits hv)).number
  exact ⟨fs, _, hfs, hg, numbers, numbers_undefined numbers⟩

/-- Two values in scope that are the same number are the same value. -/
theorem equal_numbers (h : meaning library ⟨.named ds, rule, a⟩ = some m) {x y : Env}
    (hx : m.inScope x) (hy : m.inScope y) {n p : Nat} {v w : Value} (hv : x.lookup n = some v)
    (hw : y.lookup p = some w) {q : Rat} (hq : v.rational = some q) (hr : w.rational = some q) :
    v = w := by
  have one {x n v} (hx : m.inScope x) (hv : x.lookup n = some v) (hq : v.rational = some q) :
      v = .number q := by
    obtain ⟨s, _, _, _, -, fits, names, known, -⟩ := checked h hx
    have hn : n ∈ Fields.names ds := names ▸ Decidable.byContradiction fun no => by
      rw [lookup_none no] at hv; cases hv
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (known n hn)
    exact (fits n k v hk hv).one_form hq
  rw [one hx hv hq, one hy hw hr]

end

end Problema.General
