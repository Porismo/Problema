import Problema.Depends
import Problema.Stated
/-!
A question of the dictionary as a value. It has one answer at most, so an expression can use the
answer, whatever proof has found it.
-/

namespace Problema.General

/-! ### One answer -/

private theorem at_most {X : Type} {p : X → Prop} {n k : Nat} (h : (Ask.count p).valid (some n))
    (g : Fin k → X) (inj : Function.Injective g) (sub : ∀ i, p (g i)) : k ≤ n := by
  obtain ⟨f, _, cover⟩ := h
  have nd : ((List.finRange k).map g).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange k).imp fun ne eq => ne (inj eq))
  have small : (List.finRange k).map g ⊆ (List.finRange n).map f := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    obtain ⟨j, e⟩ := (cover _).mp (sub i)
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, e⟩
  simpa using nd.length_le_of_subset small

private theorem finite {X : Type} {p : X → Prop} {n : Nat} (h : (Ask.count p).valid (some n)) :
    ¬ (Ask.count p).valid none := by
  rintro ⟨g, i, t⟩
  exact Nat.not_succ_le_self n
    (at_most h (fun j : Fin (n + 1) => g j.val) (fun _ _ e => Fin.ext (i e)) fun _ => t _)

/-- A set of solutions has one size. -/
theorem count_one {X : Type} {p : X → Prop} {a b : Option Nat} (u : (Ask.count p).valid a)
    (v : (Ask.count p).valid b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (finite v u).elim
  · exact (finite u v).elim
  have fwd {m n : Nat} (x : (Ask.count p).valid (some m)) (y : (Ask.count p).valid (some n)) :
      m ≤ n := by
    obtain ⟨f, i, c⟩ := x
    exact at_most y f i fun t => (c _).mpr ⟨t, rfl⟩
  exact congrArg some (Nat.le_antisymm (fwd u v) (fwd v u))

/-- Two neighbours with nothing between them. -/
private def Gap (o : (C : Type) × LE C) : Prop :=
  ∃ a b, o.2.le a b ∧ ¬ o.2.le b a ∧ ∀ c, o.2.le c a ∨ o.2.le b c

private theorem gap_int : Gap ⟨Int, inferInstance⟩ :=
  ⟨(0 : Int), (1 : Int), by decide, by decide, fun c =>
    (by omega : ∀ c : Int, c ≤ 0 ∨ 1 ≤ c) c⟩

private theorem gap_rat : ¬ Gap ⟨Rat, inferInstance⟩ := by
  rintro ⟨a, b, h, k, m⟩
  change a ≤ b at h
  change ¬ b ≤ a at k
  have := m ((a + b) / 2)
  change (a + b) / 2 ≤ a ∨ b ≤ (a + b) / 2 at this
  grind

private theorem orders_differ (h : Rat = Int)
    (k : HEq (inferInstance : LE Rat) (inferInstance : LE Int)) : False :=
  gap_rat ((Sigma.ext h k : (⟨Rat, inferInstance⟩ : (C : Type) × LE C) = ⟨Int, inferInstance⟩) ▸ gap_int)

theorem Number.eq_int {C : Type} {i : LE C} {c : C} {v : Value} (h : Number C i c v) :
    (t : C = Int) → HEq i (inferInstance : LE Int) → v = .int (cast t c) := by
  cases h with
  | int => intro _ _; rfl
  | rational => intro t o; exact (orders_differ t o).elim

theorem Number.eq_rational {C : Type} {i : LE C} {c : C} {v : Value} (h : Number C i c v) :
    (t : C = Rat) → HEq i (inferInstance : LE Rat) → v = .number (cast t c) := by
  cases h with
  | int => intro t o; exact (orders_differ t.symm o.symm).elim
  | rational => intro _ _; rfl

theorem Number.one {C : Type} {i : LE C} {a b : C} {v w : Value} (ha : Number C i a v)
    (hb : Number C i b w) (h : i.le a b) (k : i.le b a) : v = w := by
  cases ha with
  | int => rw [hb.eq_int rfl .rfl]; exact congrArg Value.int (Int.le_antisymm h k)
  | rational => rw [hb.eq_rational rfl .rfl]; exact congrArg Value.number (Rat.le_antisymm h k)

theorem classify_one {X : Type} {p : X → Prop} {s t : Ask.Shape}
    (hs : (Domain.classify p).valid s) (ht : (Domain.classify p).valid t) : s = t := by
  cases s <;> cases t <;> simp only [Domain.classify, Ask.one, Ask.unique] at hs ht <;>
    first | rfl | grind

theorem classifySize_one {X : Type} {p : X → Prop} {s t : Ask.Shape}
    (hs : (classifySize p).valid s) (ht : (classifySize p).valid t) : s = t := by
  obtain ⟨a, ha, rfl⟩ := hs
  obtain ⟨b, hb, rfl⟩ := ht
  rw [count_one ha hb]

/-- Solutions beyond all limits: there is one, there is another one, and no limits hold. -/
private theorem beyond {p : Int → Prop} (h : ∀ lo hi : Int, ∃ x, p x ∧ (x < lo ∨ hi < x)) :
    (∃ x, p x) ∧ (¬ ∃ x, p x ∧ ∀ y, p y → y = x) ∧ ¬ ∃ lo hi, ∀ x, p x → lo ≤ x ∧ x ≤ hi := by
  refine ⟨(h 0 0).imp fun _ => And.left, ?_, ?_⟩
  · rintro ⟨x, -, only⟩
    obtain ⟨y, hy, out⟩ := h x x
    have := only y hy
    omega
  · rintro ⟨lo, hi, all⟩
    obtain ⟨y, hy, out⟩ := h lo hi
    have := all y hy
    omega

theorem classifyInt_one {p : Int → Prop} {s t : Ask.Shape}
    (hs : (Ask.classify p).valid s) (ht : (Ask.classify p).valid t) : s = t := by
  cases s <;> cases t <;> simp only [Ask.classify, Ask.unique] at hs ht <;> first
    | rfl
    | grind
    | exact absurd (beyond ht).1 hs
    | exact absurd (beyond hs).1 ht
    | exact absurd hs (beyond ht).2.1
    | exact absurd ht (beyond hs).2.1
    | exact absurd hs.2 (beyond ht).2.2
    | exact absurd ht.2 (beyond hs).2.2

/-- A question has one answer at most. -/
theorem Answers.one {X A : Type} {p : X → Prop} {q : Question X A} {v w : Value}
    (h : Answers p q v) (k : Answers p q w) : v = w := by
  cases q with
  | count =>
    obtain ⟨_, h, rfl⟩ := h
    obtain ⟨_, k, rfl⟩ := k
    rw [Option.some.inj (count_one h k)]
  | prove claim =>
    obtain ⟨_, h, rfl⟩ := h
    obtain ⟨_, k, rfl⟩ := k
    rw [Bool.eq_iff_iff.mpr (h.trans k.symm)]
  | classify =>
    obtain ⟨_, h, rfl⟩ := h
    obtain ⟨_, k, rfl⟩ := k
    rw [classify_one h k]
  | classifySize =>
    obtain ⟨_, h, rfl⟩ := h
    obtain ⟨_, k, rfl⟩ := k
    rw [classifySize_one h k]
  | classifyInt =>
    obtain ⟨_, h, rfl⟩ := h
    obtain ⟨_, k, rfl⟩ := k
    rw [classifyInt_one h k]
  | min f =>
    obtain ⟨x, h, hv⟩ := h
    obtain ⟨y, k, hw⟩ := k
    exact hv.one hw (h.2 y k.1) (k.2 x h.1)
  | max f =>
    obtain ⟨x, h, hv⟩ := h
    obtain ⟨y, k, hw⟩ := k
    have h := (Ask.greatest_iff ..).mp h
    have k := (Ask.greatest_iff ..).mp k
    exact hv.one hw (k.2 x h.1) (h.2 y k.1)
  | one => exact h.elim
  | unique => exact h.elim
  | all => exact h.elim

theorem worth_eq {q : Statement} {X A : Type} {m : Meaning X A} {v : Value}
    (h : @Problema.meaning ⟨[]⟩ q = some ⟨X, A, m⟩) (a : Answers m.feasible m.question v) :
    worth q = some v := by
  have one : ∀ w, (∃ r, @Problema.meaning ⟨[]⟩ q = some r ∧
      Answers r.meaning.feasible r.meaning.question w) → w = v := by
    rintro w ⟨r, hr, hw⟩
    cases hr.symm.trans h
    exact hw.one a
  unfold worth the
  split
  · next e => exact congrArg some (one _ e.choose_spec.1)
  · next e => exact (e ⟨v, ⟨_, h, a⟩, one⟩).elim

theorem worth_none {q : Statement} {X A : Type} {m : Meaning X A}
    (h : @Problema.meaning ⟨[]⟩ q = some ⟨X, A, m⟩) (a : ∀ v, ¬ Answers m.feasible m.question v) :
    worth q = none := by
  unfold worth the
  split
  · next e =>
    obtain ⟨r, hr, hw⟩ := e.choose_spec.1
    cases hr.symm.trans h
    exact (a _ hw).elim
  · rfl

/-! ### From certificates to answers

A certificate proves the answer to one question. These lemmas say which value it is. -/

section
variable {X A : Type} {p : X → Prop} {v : Value}

theorem Answers.count {n : Nat} (h : (Ask.count p).valid (some n)) : Answers p .count (.int n) :=
  ⟨n, h, rfl⟩

/-- An infinite number of solutions is no number. -/
theorem Answers.countless (h : (Ask.count p).valid none) (v : Value) : ¬ Answers p .count v :=
  fun ⟨_, k, _⟩ => nomatch count_one h k

theorem Answers.prove {claim : X → Prop} (h : (Ask.prove (∀ x, p x → claim x)).valid ()) :
    Answers p (.prove claim) (.bit true) :=
  ⟨true, ⟨fun _ => h, fun _ => rfl⟩, rfl⟩

theorem Answers.disprove {claim : X → Prop} (h : ¬ (Ask.prove (∀ x, p x → claim x)).coherent) :
    Answers p (.prove claim) (.bit false) :=
  ⟨false, ⟨nofun, fun k => (h k).elim⟩, rfl⟩

theorem Answers.classify {s : Ask.Shape} (h : (Domain.classify p).valid s) :
    Answers p .classify (.word (label s)) :=
  ⟨s, h, rfl⟩

theorem Answers.classifySize {s : Ask.Shape} (h : (Problema.classifySize p).valid s) :
    Answers p .classifySize (.word (label s)) :=
  ⟨s, h, rfl⟩

theorem Answers.classifyInt {p : Int → Prop} {s : Ask.Shape} (h : (Ask.classify p).valid s) :
    Answers p .classifyInt (.word (label s)) :=
  ⟨s, h, rfl⟩

/-- A cost that is a number. -/
class Cost (C : Type) [i : LE C] where
  value : C → Value
  number : ∀ c, Number C i c (value c)

instance : Cost Int := ⟨.int, .int⟩
instance : Cost Rat := ⟨.number, .rational⟩

theorem Answers.min {C : Type} [LE C] [Cost C] {f : X → C} {x : X}
    (h : (Ask.optimize p f).valid x) (e : Cost.value (f x) = v) : Answers p (.min f) v :=
  ⟨x, h, e ▸ Cost.number _⟩

theorem Answers.max {C : Type} [LE C] [Reverse C] [Cost C] {f : X → C} {x : X}
    (h : (Ask.greatest p f).valid x) (e : Cost.value (f x) = v) : Answers p (.max f) v :=
  ⟨x, h, e ▸ Cost.number _⟩

/-- There is no least cost. -/
theorem Answers.unbounded {C : Type} [LE C] {f : X → C} (h : ¬ (Ask.optimize p f).coherent)
    (v : Value) : ¬ Answers p (.min f) v :=
  fun ⟨x, k, _⟩ => h ⟨x, k⟩

/-- There is no greatest cost. -/
theorem Answers.unlimited {C : Type} [LE C] [Reverse C] {f : X → C}
    (h : ¬ (Ask.greatest p f).coherent) (v : Value) : ¬ Answers p (.max f) v :=
  fun ⟨x, k, _⟩ => h ⟨x, k⟩

end

/-- A question of the dictionary with its answer, for some values of the names around it. There
is no value if the question has no answer that is one. -/
structure Fact where
  question : Fields
  names : Env
  value : Option Value
  holds : reply question names = value

section
variable {X A : Type} {topic : Topic} {json english : String} {reference : Meaning X A}
  {fs ds : Fields} {r : Env} {v : Value}

/-- A certificate is about the question that the names give. -/
theorem reply_eq (h : Stated topic json english reference) (listed : topic ∈ dictionary)
    (filled : pointIn r fs = some ds)
    (text : json = String.ofList (Print.json false (.object ds) []))
    (plain : Print.ascii (.object ds) = true) :
    ∃ q, reply fs r = worth q ∧ @Problema.meaning ⟨[]⟩ q = some ⟨X, A, reference⟩ := by
  obtain ⟨q, hj, -, hm⟩ := h
  rw [Json.question, Print.read_json text plain, Option.bind_some] at hj
  exact ⟨q, by rw [reply, filled, Option.bind_some, hj, Option.bind_some], Topic.whole listed hm⟩

/-- The answer that a certificate proves. -/
def Fact.answer (h : Stated topic json english reference) (listed : topic ∈ dictionary)
    (filled : pointIn r fs = some ds)
    (text : json = String.ofList (Print.json false (.object ds) []))
    (plain : Print.ascii (.object ds) = true)
    (a : Answers reference.feasible reference.question v) : Fact where
  question := fs
  names := r
  value := some v
  holds := by
    obtain ⟨q, hq, hm⟩ := reply_eq h listed filled text plain
    rw [hq, worth_eq hm a]

/-- A certificate proves that there is no answer. -/
def Fact.nothing (h : Stated topic json english reference) (listed : topic ∈ dictionary)
    (filled : pointIn r fs = some ds)
    (text : json = String.ofList (Print.json false (.object ds) []))
    (plain : Print.ascii (.object ds) = true)
    (a : ∀ v, ¬ Answers reference.feasible reference.question v) : Fact where
  question := fs
  names := r
  value := none
  holds := by
    obtain ⟨q, hq, hm⟩ := reply_eq h listed filled text plain
    rw [hq, worth_none hm a]

/-- What a certificate proves about the answer, it proves about the question itself. -/
theorem Fact.valid {compiled : Meaning X A} {p : Problem A} {a : A}
    (h : Released reference compiled p a) : reference.problem.valid a :=
  (release_faithful h).validity

theorem Fact.refuted {compiled : Meaning X A} {p : Problem A}
    (h : Faithful reference compiled p ∧ ¬ p.coherent) : ¬ reference.problem.coherent :=
  h.1.transfer.symm ▸ h.2

end

/-! ### Finding an answer -/

mutual
/-- Whether two texts are the same. -/
def same : Data → Data → Bool
  | .int i, .int j => decide (i = j)
  | .bool a, .bool b => decide (a = b)
  | .word v, .word w => Nat.beq v w
  | .list xs, .list ys => sameItems xs ys
  | .object fs, .object gs => sameFields fs gs
  | _, _ => false
termination_by structural x => x
def sameItems : Items → Items → Bool
  | .nil, .nil => true
  | .cons x xs, .cons y ys => same x y && sameItems xs ys
  | _, _ => false
termination_by structural x => x
def sameFields : Fields → Fields → Bool
  | .nil, .nil => true
  | .cons m x fs, .cons n y gs => Nat.beq m n && (same x y && sameFields fs gs)
  | _, _ => false
termination_by structural x => x
end

mutual
theorem same_eq : (x y : Data) → same x y = true → x = y
  | .int i, y, h => by cases y <;> simp_all [same]
  | .bool a, y, h => by cases y <;> simp_all [same]
  | .word v, y, h => by cases y <;> simp_all [same]
  | .list xs, y, h => by
    cases y <;> rw [same] at h <;> first | contradiction | rw [sameItems_eq xs _ h]
  | .object fs, y, h => by
    cases y <;> rw [same] at h <;> first | contradiction | rw [sameFields_eq fs _ h]
theorem sameItems_eq : (xs ys : Items) → sameItems xs ys = true → xs = ys
  | .nil, .nil, _ => rfl
  | .cons x xs, .cons y ys, h => by
    rw [sameItems, Bool.and_eq_true] at h
    rw [same_eq x y h.1, sameItems_eq xs ys h.2]
  | .nil, .cons _ _, h | .cons _ _, .nil, h => by simp [sameItems] at h
theorem sameFields_eq : (fs gs : Fields) → sameFields fs gs = true → fs = gs
  | .nil, .nil, _ => rfl
  | .cons m x fs, .cons n y gs, h => by
    rw [sameFields, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, same_eq x y h.2.1, sameFields_eq fs gs h.2.2]
  | .nil, .cons _ _ _, h | .cons _ _ _, .nil, h => by simp [sameFields] at h
end

/-- The answer to a question for these values of the names around it, if a fact says it. `some
none` means that the question has no answer that is one value. -/
def given (facts : List Fact) (fs : Fields) (r : Env) : Option (Option Value) :=
  (facts.find? fun f => sameFields f.question fs &&
    (pointersIn fs).all fun n => decide (f.names.lookup n = r.lookup n)).map Fact.value

theorem given_correct {facts : List Fact} {fs : Fields} {r : Env} {v : Option Value}
    (h : given facts fs r = some v) : reply fs r = v := by
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  have test := List.find?_some hf
  rw [Bool.and_eq_true] at test
  have agree : Agree (pointersIn fs) f.names r := fun n hn =>
    of_decide_eq_true (List.all_eq_true.mp test.2 n hn)
  rw [← reply_agree agree, ← sameFields_eq _ _ test.1, f.holds]

/-! ### In a certificate -/

open Lean Meta Elab Tactic Term

/-- `fields% "json"` stands for the names and values of a JSON object. -/
elab "fields% " text:str : term => do
  let some (.object fs) := Json.read text.getString | throwError "the text is no object"
  return fs.expr

/-- Leave an equation to the kernel. -/
elab "computed" : tactic => liftMetaTactic fun goal => goal.withContext do
  let (``Eq, #[_, a, _]) := (← instantiateMVars (← goal.getType)).getAppFnArgs
    | throwError "expected an equation"
  goal.assign (← mkEqRefl a)
  return []

/-- Find a topic in the dictionary. -/
macro "listed" : tactic =>
  `(tactic| repeat' first | exact List.Mem.head _ | refine List.Mem.tail _ ?_)

/-- `fact% "question" names "filled" stated proof` is the answer that a certificate proves. It takes
the question in the expression, the values of the names around it, the question that they give,
the theorem about its texts and a proof of the answer. -/
macro "fact% " question:str names:term:max filled:str stated:term:max proof:term:max : term =>
  `(Fact.answer (fs := fields% $question) (ds := fields% $filled) (r := $names) $stated
    (by listed) (by computed) (by computed) (by computed) $proof)

/-- The same for a question without an answer. -/
macro "nothing% " question:str names:term:max filled:str stated:term:max proof:term:max : term =>
  `(Fact.nothing (fs := fields% $question) (ds := fields% $filled) (r := $names) $stated
    (by listed) (by computed) (by computed) (by computed) $proof)

end Problema.General
