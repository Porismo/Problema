import Problema.General
/-!
A search over the values of several names. Each name has a list of values that can
depend on the other names. `plan` puts the names in an order in which each list is
known when it is needed, and tests each part of the rule as soon as its names have
values. `walk` finds the rows. `search` first tests what depends on none of the names.
The theorems say that it finds each solution once.
-/

namespace Problema.General

/-- Two environments give the same values to these names. -/
def Agree (ns : List Nat) (a b : Env) : Prop := ∀ n ∈ ns, a.lookup n = b.lookup n

theorem Agree.append {ns : List Nat} {a b : Env} (h : Agree ns a b) (x : Env) :
    Agree ns (x ++ a) (x ++ b) := fun n hn => by
  rw [List.lookup_append, List.lookup_append, h n hn]

theorem Agree.left {ms ns : List Nat} {a b : Env} (h : Agree (ms ++ ns) a b) : Agree ms a b :=
  fun n hn => h n (List.mem_append_left _ hn)

theorem Agree.right {ms ns : List Nat} {a b : Env} (h : Agree (ms ++ ns) a b) : Agree ns a b :=
  fun n hn => h n (List.mem_append_right _ hn)

theorem Agree.symm {ns : List Nat} {a b : Env} (h : Agree ns a b) : Agree ns b a :=
  fun n hn => (h n hn).symm

/-- The names that have a value. -/
def named (x : Env) : List Nat := x.map Prod.fst

theorem lookup_none {n : Nat} : {x : Env} → n ∉ named x → x.lookup n = none
  | [], _ => rfl
  | (m, v) :: x, h => by
    have h : n ≠ m ∧ n ∉ named x := by simpa [named] using h
    rw [List.lookup, beq_false_of_ne h.1]
    exact lookup_none h.2

theorem lookup_some {n : Nat} : {x : Env} → n ∈ named x → ∃ v, x.lookup n = some v
  | (m, v) :: x, h => by
    by_cases e : n = m
    · exact ⟨v, by rw [List.lookup, beq_iff_eq.mpr e]⟩
    · rw [List.lookup, beq_false_of_ne e]
      exact lookup_some ((List.mem_cons.mp h).resolve_left e)

/-! ### What is searched -/

/-- A condition and the names on which it depends. -/
structure Part where
  names : List Nat
  value : Fun

/-- A name, the values that it can have and the names on which these depend. -/
structure Choice where
  name : Nat
  names : List Nat
  values : Env → List Value

def Part.Sound (p : Part) : Prop := ∀ a b, Agree p.names a b → p.value a = p.value b

structure Choice.Sound (c : Choice) : Prop where
  depends : ∀ a b, Agree c.names a b → ∀ v, v ∈ c.values a ↔ v ∈ c.values b
  once : ∀ r, (c.values r).Nodup

/-- Every name has one of its values and every condition is true. -/
def Holds (cs : List Choice) (ps : List Part) (y : Env) : Prop :=
  (∀ c ∈ cs, ∃ v, y.lookup c.name = some v ∧ v ∈ c.values y) ∧
    ∀ p ∈ ps, p.value y = some (.bit true)

/-- The value `true`. -/
def yes : Option Value → Bool
  | some (.bit b) => b
  | _ => false

theorem yes_iff {v : Option Value} : yes v = true ↔ v = some (.bit true) := by
  unfold yes
  split <;> simp_all

/-! ### The search -/

/-- Choose a value for a name, then test the conditions that this decides. -/
structure Step where
  choice : Choice
  tests : List Part

/-- None of the names still has to be chosen. -/
def ready (waiting names : List Nat) : Bool := names.all fun n => !waiting.contains n

/-- The first choice whose values are known, then the others. If there is none, the
choices depend on each other in a circle and there is no plan. -/
def plan : Nat → List Choice → List Part → Option (List Step)
  | _, [], ps => if ps.isEmpty then some [] else none
  | 0, _ :: _, _ => none
  | n + 1, c :: cs, ps =>
    ((c :: cs).find? fun d => ready ((c :: cs).map Choice.name) d.names).bind fun c' =>
      let rest := (c :: cs).filter fun d => d.name != c'.name
      let waiting := rest.map Choice.name
      (plan n rest (ps.filter fun p => !ready waiting p.names)).map fun steps =>
        ⟨c', ps.filter fun p => ready waiting p.names⟩ :: steps

def walk : List Step → Env → List Env
  | [], r => [r]
  | s :: ss, r => (s.choice.values r).flatMap fun v =>
    if s.tests.all fun p => yes (p.value ((s.choice.name, v) :: r)) then
      walk ss ((s.choice.name, v) :: r) else []

theorem ready_iff {ws ns : List Nat} : ready ws ns = true ↔ ∀ n ∈ ns, n ∉ ws := by
  simp [ready]

/-- Names that are not mentioned do not matter. -/
theorem agree_of_ready {ws ns : List Nat} (h : ready ws ns = true) {z r : Env}
    (hz : ∀ n ∈ named z, n ∈ ws) : Agree ns (z ++ r) r := fun n hn => by
  rw [List.lookup_append, lookup_none fun hm => ready_iff.mp h n hn (hz n hm)]
  rfl

/-- The names in the order in which a walk chooses them, the last one first. -/
def chosen (ss : List Step) : List Nat := (ss.map fun s => s.choice.name).reverse

theorem chosen_cons (s : Step) (ss : List Step) :
    chosen (s :: ss) = chosen ss ++ [s.choice.name] := by
  simp [chosen]

theorem plan_names : (n : Nat) → (cs : List Choice) → (ps : List Part) → {ss : List Step} →
    plan n cs ps = some ss → ∀ m, m ∈ chosen ss ↔ m ∈ cs.map Choice.name
  | n, [], ps, ss, h, m => by
    rw [plan] at h
    split at h
    · cases h; simp [chosen]
    · contradiction
  | n + 1, c :: cs, ps, ss, h, m => by
    rw [plan] at h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    have hd := List.mem_of_find?_eq_some hd
    rw [chosen_cons, List.mem_append, plan_names n _ _ ht m, List.mem_singleton]
    simp only [List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
    constructor
    · rintro (⟨e, ⟨he, -⟩, rfl⟩ | rfl)
      · exact ⟨e, he, rfl⟩
      · exact ⟨d, hd, rfl⟩
    · rintro ⟨e, he, rfl⟩
      by_cases h : e.name = d.name
      · exact .inr h
      · exact .inl ⟨e, ⟨he, h⟩, rfl⟩

theorem eq_of_name : {cs : List Choice} → (cs.map Choice.name).Nodup → {c d : Choice} →
    c ∈ cs → d ∈ cs → c.name = d.name → c = d
  | b :: cs, nd, c, d, hc, hd, e => by
    have nd := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hc with rfl | hc' <;> rcases List.mem_cons.mp hd with rfl | hd'
    · rfl
    · exact absurd (by rw [e]; exact List.mem_map_of_mem hd') nd.1
    · exact absurd (by rw [← e]; exact List.mem_map_of_mem hc') nd.1
    · exact eq_of_name nd.2 hc' hd' e

theorem Holds.agree {cs : List Choice} {ps : List Part} (hc : ∀ c ∈ cs, c.Sound)
    (hp : ∀ p ∈ ps, p.Sound) {a b : Env} (h : ∀ n, a.lookup n = b.lookup n) (ha : Holds cs ps a) :
    Holds cs ps b :=
  ⟨fun c m => by
    obtain ⟨v, hv, hd⟩ := ha.1 c m
    exact ⟨v, h _ ▸ hv, ((hc c m).depends a b (fun n _ => h n) v).mp hd⟩,
   fun p m => (hp p m a b fun n _ => h n) ▸ ha.2 p m⟩

/-- One step of a walk: the choice and the tests that it decides, then the rest. -/
theorem holds_step {cs : List Choice} {ps : List Part} (hc : ∀ c ∈ cs, c.Sound)
    (hp : ∀ p ∈ ps, p.Sound) (nd : (cs.map Choice.name).Nodup) {c : Choice} (m : c ∈ cs)
    (rc : ready (cs.map Choice.name) c.names = true) {ws : List Nat}
    (hw : ws = (cs.filter fun d => d.name != c.name).map Choice.name) {z r : Env} {v : Value}
    (hz : ∀ n ∈ named z, n ∈ ws) :
    Holds cs ps (z ++ (c.name, v) :: r) ↔
      v ∈ c.values r ∧ (∀ p ∈ ps.filter fun p => ready ws p.names,
        p.value ((c.name, v) :: r) = some (.bit true)) ∧
      Holds (cs.filter fun d => d.name != c.name) (ps.filter fun p => !ready ws p.names)
        (z ++ (c.name, v) :: r) := by
  subst hw
  have hz' : ∀ n ∈ named (z ++ [(c.name, v)]), n ∈ cs.map Choice.name := by
    intro n hn
    rw [named, List.map_append, List.mem_append] at hn
    rcases hn with hn | hn
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (hz n hn)
      exact List.mem_map_of_mem (List.mem_filter.mp hd).1
    · rw [List.mem_singleton.mp hn]
      exact List.mem_map_of_mem m
  have hl : (z ++ (c.name, v) :: r).lookup c.name = some v := by
    rw [List.lookup_append, lookup_none]
    · simp [List.lookup]
    · intro h
      obtain ⟨d, hd, e⟩ := List.mem_map.mp (hz _ h)
      simp [e] at hd
  have hd : ∀ w, w ∈ c.values (z ++ (c.name, v) :: r) ↔ w ∈ c.values r := by
    have := agree_of_ready rc (r := r) hz'
    rw [List.append_assoc] at this
    exact (hc c m).depends _ _ this
  have ht : ∀ p ∈ ps, ready ((cs.filter fun d => d.name != c.name).map Choice.name) p.names = true →
      p.value (z ++ (c.name, v) :: r) = p.value ((c.name, v) :: r) :=
    fun p hm hr => hp p hm _ _ (agree_of_ready hr hz)
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨w, hw, hv⟩ := h.1 c m
      cases hl.symm.trans hw
      exact (hd v).mp hv
    · intro p hm
      have := List.mem_filter.mp hm
      exact ht p this.1 this.2 ▸ h.2 p this.1
    · exact fun d hd => h.1 d (List.mem_filter.mp hd).1
    · exact fun p hm => h.2 p (List.mem_filter.mp hm).1
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun d hm => ?_, fun p hm => ?_⟩
    · by_cases e : d.name = c.name
      · have : d = c := eq_of_name nd hm m e
        subst this
        exact ⟨v, hl, (hd v).mpr h1⟩
      · exact h3 d (List.mem_filter.mpr ⟨hm, by simpa using e⟩)
    · by_cases e : ready ((cs.filter fun d => d.name != c.name).map Choice.name) p.names = true
      · exact ht p hm e ▸ h2 p (List.mem_filter.mpr ⟨hm, e⟩)
      · exact h4 p (List.mem_filter.mpr ⟨hm, by simpa using e⟩)

theorem mem_walk : (n : Nat) → (cs : List Choice) → (ps : List Part) → {ss : List Step} →
    plan n cs ps = some ss → (∀ c ∈ cs, c.Sound) → (∀ p ∈ ps, p.Sound) →
    (cs.map Choice.name).Nodup → ∀ r y, y ∈ walk ss r ↔
      (∃ z, y = z ++ r ∧ named z = chosen ss) ∧ Holds cs ps y
  | n, [], ps, ss, h, _, _, _, r, y => by
    rw [plan] at h
    split at h
    · next e =>
      cases h
      cases List.isEmpty_iff.mp e
      simp [walk, chosen, named, Holds]
    · contradiction
  | n + 1, c :: cs, ps, ss, h, hc, hp, nd, r, y => by
    rw [plan] at h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    have hm := List.mem_of_find?_eq_some hd
    have hr := List.find?_some hd
    have names := plan_names n _ _ ht
    have ih := mem_walk n _ _ ht (fun d hd => hc d (List.mem_filter.mp hd).1)
      (fun p hp' => hp p (List.mem_filter.mp hp').1) 
      (nd.sublist (List.filter_sublist.map _))
    rw [walk, List.mem_flatMap]
    constructor
    · rintro ⟨v, hv, hy⟩
      split at hy
      · next tests =>
        obtain ⟨⟨z, rfl, hz⟩, hy⟩ := (ih _ _).mp hy
        refine ⟨⟨z ++ [(d.name, v)], by simp, by simp [named, chosen_cons, ← hz]⟩, ?_⟩
        refine (holds_step hc hp nd hm hr rfl fun n hn => (names n).mp (hz ▸ hn)).mpr
          ⟨hv, fun p hp' => yes_iff.mp (List.all_eq_true.mp tests p hp'), hy⟩
      · nomatch hy
    · rintro ⟨⟨z, rfl, hz⟩, hy⟩
      rw [chosen_cons, named] at hz
      obtain ⟨z, t, rfl, hz', ht⟩ := List.map_eq_append_iff.mp hz
      obtain ⟨⟨m, v⟩, rfl, rfl⟩ := List.map_eq_singleton_iff.mp ht
      rw [List.append_assoc] at hy ⊢
      have := (holds_step hc hp nd hm hr rfl fun n hn => (names n).mp (hz' ▸ hn)).mp hy
      refine ⟨v, this.1, ?_⟩
      split
      · exact (ih _ _).mpr ⟨⟨z, rfl, hz'⟩, this.2.2⟩
      · next h => exact absurd (List.all_eq_true.mpr fun p hp' => yes_iff.mpr (this.2.1 p hp')) h

/-- Two rows that a walk finds differ in the value of a name. -/
theorem walk_once : (n : Nat) → (cs : List Choice) → (ps : List Part) → {ss : List Step} →
    plan n cs ps = some ss → (∀ c ∈ cs, c.Sound) → (∀ p ∈ ps, p.Sound) →
    (cs.map Choice.name).Nodup → ∀ r, (walk ss r).Pairwise fun a b =>
      ∃ m ∈ cs.map Choice.name, a.lookup m ≠ b.lookup m
  | n, [], ps, ss, h, _, _, _, r => by
    rw [plan] at h
    split at h
    · cases h; exact List.pairwise_singleton _ _
    · contradiction
  | n + 1, c :: cs, ps, ss, h, hc, hp, nd, r => by
    rw [plan] at h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    have hm := List.mem_of_find?_eq_some hd
    have ih := walk_once n _ _ ht (fun d hd => hc d (List.mem_filter.mp hd).1)
      (fun p hp' => hp p (List.mem_filter.mp hp').1) (nd.sublist (List.filter_sublist.map _))
    have mem := mem_walk n _ _ ht (fun d hd => hc d (List.mem_filter.mp hd).1)
      (fun p hp' => hp p (List.mem_filter.mp hp').1) (nd.sublist (List.filter_sublist.map _))
    have value {r y : Env} {v : Value} (h : y ∈ walk ts ((d.name, v) :: r)) :
        y.lookup d.name = some v := by
      obtain ⟨⟨z, rfl, hz⟩, -⟩ := (mem _ _).mp h
      rw [List.lookup_append, lookup_none]
      · simp [List.lookup]
      · intro h
        obtain ⟨e, he, e'⟩ := List.mem_map.mp ((plan_names n _ _ ht _).mp (hz ▸ h))
        simp [e'] at he
    rw [walk]
    refine List.pairwise_flatMap.mpr ⟨fun v _ => ?_, ((hc d hm).once r).imp ?_⟩
    · split
      · refine (ih _).imp ?_
        rintro a b ⟨m, hm, e⟩
        exact ⟨m, (List.filter_sublist.map _).mem hm, e⟩
      · exact .nil
    · intro v w ne a ha b hb
      split at ha
      · split at hb
        · refine ⟨d.name, List.mem_map_of_mem hm, ?_⟩
          rw [value ha, value hb]
          exact fun e => ne (Option.some.inj e)
        · nomatch hb
      · nomatch ha

/-! ### Rows -/

/-- Every name in order, with one of the values that it can have. -/
def Row : List (Nat × (Env → Value → Prop)) → Env → Env → Prop
  | [], _, x => x = []
  | (n, D) :: ds, r, x => ∃ v y, x = (n, v) :: y ∧ D r v ∧ Row ds r y

/-- A name and the values that it can have. -/
def Choice.domain (c : Choice) : Nat × (Env → Value → Prop) := (c.name, fun r v => v ∈ c.values r)

/-- The names with their values, in order. -/
def arrange : List Nat → Env → Env
  | [], _ => []
  | n :: ns, y =>
    match y.lookup n with
    | some v => (n, v) :: arrange ns y
    | none => arrange ns y

theorem row_iff : {ds : List (Nat × (Env → Value → Prop))} → (ds.map Prod.fst).Nodup →
    {r x : Env} → (Row ds r x ↔ named x = ds.map Prod.fst ∧
      ∀ d ∈ ds, ∃ v, x.lookup d.1 = some v ∧ d.2 r v)
  | [], _, r, x => by simp [Row, named]
  | (n, D) :: ds, nd, r, x => by
    have nd := List.nodup_cons.mp nd
    have ne : ∀ d ∈ ds, (d.1 == n) = false := fun d hd =>
      beq_false_of_ne fun e => nd.1 (List.mem_map.mpr ⟨d, hd, e⟩)
    rw [Row]
    constructor
    · rintro ⟨v, y, rfl, hv, hy⟩
      obtain ⟨names, all⟩ := (row_iff nd.2).mp hy
      refine ⟨by simp [named, ← names], fun d hd => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨v, by simp [List.lookup], hv⟩
      · rw [List.lookup, ne d hd]
        exact all d hd
    · rintro ⟨names, all⟩
      match x, names with
      | (m, v) :: y, names =>
        obtain ⟨rfl, names'⟩ := List.cons.inj names
        obtain ⟨w, hw, hv⟩ := all _ (.head _)
        rw [List.lookup, beq_self_eq_true] at hw
        cases hw
        refine ⟨v, y, rfl, hv, (row_iff nd.2).mpr ⟨names', fun d hd => ?_⟩⟩
        have := all d (.tail _ hd)
        rwa [List.lookup, ne d hd] at this

theorem domain_names (cs : List Choice) :
    (cs.map Choice.domain).map Prod.fst = cs.map Choice.name := by
  rw [List.map_map]; rfl

theorem lookup_arrange (y : Env) (m : Nat) : (ns : List Nat) →
    (arrange ns y).lookup m = if m ∈ ns then y.lookup m else none
  | [] => rfl
  | n :: ns => by
    rw [arrange]
    split
    · next v e =>
      by_cases h : m = n
      · subst h; simp [List.lookup, e]
      · rw [List.lookup, beq_false_of_ne h, lookup_arrange y m ns]
        simp [h]
    · next e =>
      rw [lookup_arrange y m ns]
      by_cases h : m = n
      · subst h; simp [e]
      · simp [h]

theorem named_arrange (y : Env) : (ns : List Nat) → (∀ n ∈ ns, ∃ v, y.lookup n = some v) →
    named (arrange ns y) = ns
  | [], _ => rfl
  | n :: ns, h => by
    obtain ⟨v, hv⟩ := h n (.head _)
    have := named_arrange y ns fun m hm => h m (.tail _ hm)
    rw [named] at this
    simp [arrange, hv, named, this]

/-- Rows with the same names are equal if they give the same values. -/
theorem arrange_self : {x : Env} → (named x).Nodup → {y : Env} →
    (∀ n ∈ named x, y.lookup n = x.lookup n) → arrange (named x) y = x
  | [], _, _, _ => rfl
  | (n, v) :: x, nd, y, h => by
    have nd := List.nodup_cons.mp nd
    have hv : y.lookup n = some v := by simpa [List.lookup] using h n (.head _)
    have := arrange_self (x := x) nd.2 (y := y) fun m hm => by
      have ne : m ≠ n := by rintro rfl; exact nd.1 hm
      have := h m (.tail _ hm)
      rwa [List.lookup, beq_false_of_ne ne] at this
    simp only [named, List.map_cons, arrange, hv]
    exact congrArg _ this

/-- Each solution stands in the list exactly once. The names of an entry can have another
order than in the solution, but every name has the same value. -/
structure Listed (ns : List Nat) (s : Env → Prop) (r : Env) (ys : List Env) : Prop where
  once : (ys.map (arrange ns)).Nodup
  mem : ∀ x, x ∈ ys.map (arrange ns) ↔ s x
  same : ∀ y ∈ ys, ∀ n, (arrange ns y ++ r).lookup n = y.lookup n

theorem walk_listed {cs : List Choice} {ps : List Part} {ss : List Step}
    (h : plan cs.length cs ps = some ss) (hc : ∀ c ∈ cs, c.Sound) (hp : ∀ p ∈ ps, p.Sound)
    (nd : (cs.map Choice.name).Nodup) (r : Env) :
    Listed (cs.map Choice.name) (fun x => Row (cs.map Choice.domain) (x ++ r) x ∧
      ∀ p ∈ ps, p.value (x ++ r) = some (.bit true)) r (walk ss r) := by
  let ns := cs.map Choice.name
  have nd' := domain_names cs ▸ nd
  have names := plan_names _ _ _ h
  have mem := mem_walk _ _ _ h hc hp nd r
  have value : ∀ y ∈ walk ss r, ∀ n ∈ ns, ∃ v, y.lookup n = some v := by
    intro y hy n hn
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
    obtain ⟨v, hv, -⟩ := ((mem y).mp hy).2.1 c hc
    exact ⟨v, hv⟩
  have same : ∀ y ∈ walk ss r, ∀ n, (arrange ns y ++ r).lookup n = y.lookup n := by
    intro y hy n
    rw [List.lookup_append, lookup_arrange]
    split
    · next hn =>
      obtain ⟨v, hv⟩ := value y hy n hn
      rw [hv]; rfl
    · next hn =>
      obtain ⟨⟨z, rfl, hz⟩, -⟩ := (mem y).mp hy
      rw [List.lookup_append, lookup_none fun h => hn ((names n).mp (hz ▸ h))]
  refine ⟨?_, fun x => ?_, same⟩
  · refine List.Pairwise.map _ (fun a b h => ?_) (walk_once _ _ _ h hc hp nd r)
    · obtain ⟨m, hm, ne⟩ := h
      intro e
      have := congrArg (List.lookup m) e
      rw [lookup_arrange, lookup_arrange, ite_eq_left hm, ite_eq_left hm] at this
      exact ne this
  · rw [List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have ok := Holds.agree hc hp (fun n => (same y hy n).symm) ((mem y).mp hy).2
      have nm := named_arrange y ns (value y hy)
      refine ⟨(row_iff nd').mpr ⟨nm.trans (domain_names cs).symm, List.forall_mem_map.mpr
        fun c hc => ?_⟩, ok.2⟩
      obtain ⟨v, hv, hd⟩ := ok.1 c hc
      refine ⟨v, ?_, hd⟩
      show (arrange ns y).lookup c.name = _
      rw [lookup_arrange, ite_eq_left (List.mem_map_of_mem hc)]
      rwa [same y hy] at hv
    · rintro ⟨row, tests⟩
      obtain ⟨nm, all⟩ := (row_iff nd').mp row
      rw [domain_names] at nm
      have has : ∀ n ∈ chosen ss, ∃ v, x.lookup n = some v := fun n hn =>
        lookup_some (nm ▸ (names n).mp hn)
      have agree : ∀ n, (x ++ r).lookup n = (arrange (chosen ss) x ++ r).lookup n := by
        intro n
        rw [List.lookup_append, List.lookup_append, lookup_arrange]
        split
        · rfl
        · next hn => rw [lookup_none fun h => hn ((names n).mpr (nm ▸ h))]
      have hy : arrange (chosen ss) x ++ r ∈ walk ss r := by
        refine (mem _).mpr ⟨⟨_, rfl, named_arrange x _ has⟩,
          Holds.agree hc hp agree ⟨fun c hc => ?_, tests⟩⟩
        obtain ⟨v, hv, hd⟩ := all _ (List.mem_map_of_mem hc)
        exact ⟨v, by rw [List.lookup_append, show x.lookup c.name = _ from hv]; rfl, hd⟩
      refine ⟨_, hy, ?_⟩
      show arrange (cs.map Choice.name) _ = x
      rw [← nm]
      refine arrange_self (nm ▸ nd) fun n hn => ?_
      obtain ⟨v, hv⟩ := lookup_some hn
      rw [← agree, List.lookup_append, hv]
      rfl

/-- The solutions of some choices and conditions. A condition that depends on none of the names
is tested once, before the search. -/
def search (cs : List Choice) (ps : List Part) : Option (Env → List Env) :=
  let early (p : Part) := ready (cs.map Choice.name) p.names
  (plan cs.length cs (ps.filter fun p => !early p)).map fun ss r =>
    if (ps.filter early).all fun p => yes (p.value r) then walk ss r else []

theorem search_listed {cs : List Choice} {ps : List Part} {find : Env → List Env}
    (h : search cs ps = some find) (hc : ∀ c ∈ cs, c.Sound) (hp : ∀ p ∈ ps, p.Sound)
    (nd : (cs.map Choice.name).Nodup) (r : Env) :
    Listed (cs.map Choice.name) (fun x => Row (cs.map Choice.domain) (x ++ r) x ∧
      ∀ p ∈ ps, p.value (x ++ r) = some (.bit true)) r (find r) := by
  obtain ⟨ss, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  have base := walk_listed hs hc (fun p m => hp p (List.mem_filter.mp m).1) nd r
  have same {x : Env} (row : Row (cs.map Choice.domain) (x ++ r) x) {p : Part} (m : p ∈ ps)
      (e : ready (cs.map Choice.name) p.names = true) : p.value (x ++ r) = p.value r :=
    hp p m _ _ (agree_of_ready e fun n hn => by
      rwa [((row_iff (domain_names cs ▸ nd)).mp row).1, domain_names] at hn)
  dsimp only
  split
  · next tests =>
    refine ⟨base.once, fun x => (base.mem x).trans (and_congr_right fun row => ?_), base.same⟩
    refine ⟨fun h p m => ?_, fun h p m => h p (List.mem_filter.mp m).1⟩
    by_cases e : ready (cs.map Choice.name) p.names = true
    · rw [same row m e]
      exact yes_iff.mp (List.all_eq_true.mp tests p (List.mem_filter.mpr ⟨m, e⟩))
    · exact h p (List.mem_filter.mpr ⟨m, by simpa using e⟩)
  · next tests =>
    refine ⟨.nil, fun x => ⟨nofun, fun ⟨row, h⟩ => absurd ?_ tests⟩, nofun⟩
    refine List.all_eq_true.mpr fun p m => yes_iff.mpr ?_
    have m := List.mem_filter.mp m
    rw [← same row m.1 m.2]
    exact h p m.1

end Problema.General
