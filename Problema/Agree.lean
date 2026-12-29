import Problema.Posed
/-!
The dictionary has its own reading for named unknowns with finite domains. It knows integers,
truth values and labels only, and its certificates are shorter. This file proves that it says
the same as the general language wherever both can read a question: the rows have the same
values, the same rows are solutions and the same answers are correct.
-/

namespace Problema.Agree
open Reading (Kind Entry Choice Row)
open General hiding Choice Row Kind Entry kinds

/-- The dictionary for questions without parameters. -/
local instance plain : Parameters := ⟨[]⟩

/-- A value of the dictionary and the same value in the general language. -/
def Stands : (k : Kind) → k.type → Value → Prop
  | .integer, i, v => v = .int i
  | .bit, b, v => v = .bit b
  | .label, s, v => ∃ w, v = .word w ∧ Reading.text w = some s

theorem Stands.left : {k : Kind} → {x y : k.type} → {v : Value} → Stands k x v → Stands k y v →
    x = y
  | .integer, _, _, _, h, h' => by cases h; cases h'; rfl
  | .bit, _, _, _, h, h' => by cases h; cases h'; rfl
  | .label, _, _, _, ⟨_, h, e⟩, ⟨_, h', e'⟩ => by
    cases h; cases h'; exact Option.some.inj (e.symm.trans e')

theorem text_letters {w : Nat} {s : String} (h : Reading.text w = some s) :
    (s.toList.map Char.toNat) = Word.bytes w := by
  unfold Reading.text at h
  split at h
  · next ok =>
    cases h
    rw [String.toList_ofList, List.map_map]
    refine (List.map_congr_left fun c hc => ?_).trans (List.map_id _)
    have := List.all_eq_true.mp ok c hc
    simp only [Bool.and_eq_true, Nat.ble_eq] at this
    exact (show ∀ n < 128, (Char.ofNat n).toNat = n by decide) c (by omega)
  · contradiction

theorem Stands.right : {k : Kind} → {x : k.type} → {v u : Value} → Stands k x v → Stands k x u →
    v = u
  | .integer, _, _, _, h, h' => h.trans h'.symm
  | .bit, _, _, _, h, h' => h.trans h'.symm
  | .label, _, _, _, ⟨w, h, e⟩, ⟨z, h', e'⟩ => by
    rw [h, h', ← Word.pack_bytes w, ← Word.pack_bytes z, ← text_letters e, ← text_letters e']

theorem Stands.eq_iff {k : Kind} {x y : k.type} {v u : Value} (h : Stands k x v)
    (h' : Stands k y u) :
    x = y ↔ v = u :=
  ⟨fun e => (e ▸ h).right h', fun e => (e ▸ h).left h'⟩

/-- Another kind of value stands for something else. -/
theorem Stands.kind : {k l : Kind} → {x : k.type} → {y : l.type} → {v : Value} → Stands k x v →
    Stands l y v → k = l
  | .integer, .integer, _, _, _, _, _ | .bit, .bit, _, _, _, _, _ | .label, .label, _, _, _, _,
      _ => rfl
  | .integer, .bit, _, _, _, h, h' => nomatch h.symm.trans h'
  | .bit, .integer, _, _, _, h, h' => nomatch h.symm.trans h'
  | .integer, .label, _, _, _, h, ⟨_, h', _⟩ => nomatch h.symm.trans h'
  | .bit, .label, _, _, _, h, ⟨_, h', _⟩ => nomatch h.symm.trans h'
  | .label, .integer, _, _, _, ⟨_, h', _⟩, h => nomatch h.symm.trans h'
  | .label, .bit, _, _, _, ⟨_, h', _⟩, h => nomatch h.symm.trans h'

/-! ### Expressions -/

section
variable {R : Type} {r : R} {E : Env}

/-- The entry has at the row `r` the value that the expression has for the names `E`. -/
def Is (r : R) (E : Env) (e : Entry R) (f : Fun) : Prop := ∃ v, f E = some v ∧ Stands e.kind
  (e.value r) v

/-- The same for each expression of a list. -/
def Are (r : R) (E : Env) : List (Entry R) → List Fun → Prop
  | [], [] => True
  | e :: es, f :: fs => Is r E e f ∧ Are r E es fs
  | _, _ => False

theorem Is.integer {e : Entry R} {f : Fun} {g : R → Int} (h : Is r E e f)
    (he : e.integer = some g) :
    f E = some (.int (g r)) := by
  obtain ⟨k, x⟩ := e
  obtain ⟨v, hv, s⟩ := h
  cases k
  · cases he; rw [hv, show v = _ from s]
  · contradiction
  · contradiction

theorem Is.bit {e : Entry R} {f : Fun} {g : R → Bool} (h : Is r E e f) (he : e.bit = some g) :
    f E = some (.bit (g r)) := by
  obtain ⟨k, x⟩ := e
  obtain ⟨v, hv, s⟩ := h
  cases k
  · contradiction
  · cases he; rw [hv, show v = _ from s]
  · contradiction

/-- The value of an entry that has the kind `k`. -/
theorem Is.as {e : Entry R} {f : Fun} {k : Kind} {g : R → k.type} (h : Is r E e f)
    (he : e.as k = some g) :
    ∃ v, f E = some v ∧ Stands k (g r) v := by
  obtain ⟨l, x⟩ := e
  unfold Entry.as at he
  split at he
  · next hk => cases hk; cases he; exact h
  · contradiction

theorem Are.integers : {es : List (Entry R)} → {fs : List Fun} → {gs : List (R → Int)} →
    Are r E es fs →
    es.mapM Entry.integer = some gs → fs.map (fun f => f E) = gs.map fun g => some (.int (g r))
  | [], [], _, _, h => by cases h; rfl
  | e :: es, f :: fs, gs, ⟨h, hs⟩, k => by
    rw [List.mapM_cons] at k
    obtain ⟨g, hg, k⟩ := Option.bind_eq_some_iff.mp k
    obtain ⟨gs, hgs, k⟩ := Option.bind_eq_some_iff.mp k
    cases k
    rw [List.map_cons, List.map_cons, h.integer hg, Are.integers hs hgs]
  | [], _ :: _, _, h, _ => nomatch h
  | _ :: _, [], _, h, _ => nomatch h

theorem Are.bits : {es : List (Entry R)} → {fs : List Fun} → {gs : List (R → Bool)} →
    Are r E es fs →
    es.mapM Entry.bit = some gs → fs.map (fun f => f E) = gs.map fun g => some (.bit (g r))
  | [], [], _, _, h => by cases h; rfl
  | e :: es, f :: fs, gs, ⟨h, hs⟩, k => by
    rw [List.mapM_cons] at k
    obtain ⟨g, hg, k⟩ := Option.bind_eq_some_iff.mp k
    obtain ⟨gs, hgs, k⟩ := Option.bind_eq_some_iff.mp k
    cases k
    rw [List.map_cons, List.map_cons, h.bit hg, Are.bits hs hgs]
  | [], _ :: _, _, h, _ => nomatch h
  | _ :: _, [], _, h, _ => nomatch h

/-- A chain of operations on the values. -/
theorem chained {α : Type} {op : α → α → α} {op' : Option Value → Option Value → Option Value}
    (box : α → Value)
    (same : ∀ a b, op' (some (box a)) (some (box b)) = some (box (op a b))) :
    (gs : List (R → α)) → (fs : List Fun) → {g : R → α} → {f : Fun} → f E = some (box (g r)) →
    fs.map (fun f => f E) = gs.map (fun g => some (box (g r))) →
    (fs.foldl (fun f g r => op' (f r) (g r)) f) E = some (box (Reading.chain op g gs r))
  | [], [], _, _, h, _ => h
  | _ :: gs, _ :: fs, _, _, h, k => by
    obtain ⟨k, ks⟩ := List.cons.inj k
    exact chained box same gs fs ((congr (congrArg op' h) k).trans (same _ _)) ks
  | [], _ :: _, _, _, _, k => nomatch k
  | _ :: _, [], _, _, _, k => nomatch k

/-- What an operator needs from its arguments. -/
theorem applied {library : List Family} {w : Nat} {op : List Fun → Option Fun} {x : Data}
    {xs : Items} {f : Fun}
    (known : operators.lookup w = some op) (h : term library
      (.list (.cons (.word w) (.cons x xs))) = some f)
    (hx : ∀ ds, x ≠ .object ds) :
    ∃ g gs, term library x = some g ∧ terms library xs = some gs ∧ op (g :: gs) = some f := by
  have other : ∀ u, operators.lookup u = none → w ≠ u := fun u hu e => by
    rw [e, hu] at known; contradiction
  rw [term, ite_eq_right (other _ (by decide +kernel)), operation.eq_def] at h
  split at h
  · next e => cases e
  · next ds _ e => cases e; exact absurd rfl (hx ds)
  · next e =>
    cases e
    rw [ite_eq_right (other _ (by decide +kernel)), known] at h
    obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨gs, hgs, h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨g, gs, hg, hgs, h⟩

theorem no_object {names : List (Nat × Entry R)} {x : Data} {e : Entry R}
    (h : Reading.term names x = some e) :
    ∀ ds, x ≠ .object ds := by
  rintro ds rfl
  rw [Reading.term.eq_def] at h
  simp [Reading.constant] at h

/-- Two arguments. -/
theorem applied_two {library : List Family} {w : Nat}
    {op : Option Value → Option Value → Option Value} {x y : Data} {f : Fun}
    (known : operators.lookup w = some (binary op))
    (h : term library (.list (.cons (.word w) (.cons x (.cons y .nil)))) = some f)
      (hx : ∀ ds, x ≠ .object ds) :
    ∃ g k, term library x = some g ∧ term library y = some k ∧ f = fun r => op (g r) (k r) := by
  obtain ⟨g, gs, hg, hgs, h⟩ := applied known h hx
  rw [terms] at hgs
  obtain ⟨k, hk, hgs⟩ := Option.bind_eq_some_iff.mp hgs
  rw [terms] at hgs
  cases hgs; cases h
  exact ⟨g, k, hg, hk, rfl⟩

theorem applied_one {library : List Family} {w : Nat} {op : Value → Option Value} {x : Data}
    {f : Fun}
    (known : operators.lookup w = some (unary op))
    (h : term library (.list (.cons (.word w) (.cons x .nil))) = some f)
      (hx : ∀ ds, x ≠ .object ds) :
    ∃ g, term library x = some g ∧ f = fun r => (g r).bind op := by
  obtain ⟨g, gs, hg, hgs, h⟩ := applied known h hx
  rw [terms] at hgs
  cases hgs; cases h
  exact ⟨g, hg, rfl⟩

theorem constant_is {d : Data} {e : Entry R} (h : Reading.constant d = some e)
    {library : List Family} {f : Fun}
    (k : term library d = some f) : Is r E e f := by
  unfold Reading.constant at h
  split at h
  · cases h; rw [term] at k; cases k; exact ⟨_, rfl, rfl⟩
  · cases h; rw [term] at k; cases k; exact ⟨_, rfl, rfl⟩
  · split at h
    · next hw => contradiction
    · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [term] at k; cases k; exact ⟨_, rfl, _, rfl, hs⟩
  · contradiction

/-- A list of values of one kind and the same values in the general language. -/
def Standing (k : Kind) : List k.type → List Value → Prop
  | [], [] => True
  | x :: xs, v :: vs => Stands k x v ∧ Standing k xs vs
  | _, _ => False

theorem Standing.mem {k : Kind} {x : k.type} {v : Value} (h : Stands k x v) :
    {xs : List k.type} → {vs : List Value} → Standing k xs vs → (x ∈ xs ↔ v ∈ vs)
  | [], [], _ => by simp
  | _ :: _, _ :: _, ⟨a, s⟩ => by
    rw [List.mem_cons, List.mem_cons, h.eq_iff a, Standing.mem h s]
  | [], _ :: _, s => nomatch s
  | _ :: _, [], s => nomatch s

theorem Standing.nodup {k : Kind} : {xs : List k.type} → {vs : List Value} → Standing k xs vs →
    (xs.Nodup ↔ vs.Nodup)
  | [], [], _ => by simp
  | _ :: _, _ :: _, ⟨a, s⟩ => by
    rw [List.nodup_cons, List.nodup_cons, Standing.mem a s, Standing.nodup s]
  | [], _ :: _, s => nomatch s
  | _ :: _, [], s => nomatch s

theorem Standing.left {k : Kind} : {xs : List k.type} → {vs : List Value} → Standing k xs vs →
    ∀ x ∈ xs, ∃ v ∈ vs, Stands k x v
  | [], [], _, x, h => nomatch h
  | _ :: _, v :: _, ⟨a, s⟩, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨v, by simp, a⟩
    · obtain ⟨u, m, hu⟩ := Standing.left s x h
      exact ⟨u, by simp [m], hu⟩
  | [], _ :: _, s, _, _ => nomatch s
  | _ :: _, [], s, _, _ => nomatch s

theorem Standing.right {k : Kind} : {xs : List k.type} → {vs : List Value} → Standing k xs vs →
    ∀ v ∈ vs, ∃ x ∈ xs, Stands k x v
  | [], [], _, x, h => nomatch h
  | x :: _, _ :: _, ⟨a, s⟩, v, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨x, by simp, a⟩
    · obtain ⟨y, m, hy⟩ := Standing.right s v h
      exact ⟨y, by simp [m], hy⟩
  | [], _ :: _, s, _, _ => nomatch s
  | _ :: _, [], s, _, _ => nomatch s

/-- Values of one kind have values of that kind. -/
theorem Are.alike {k : Kind} : {es : List (Entry R)} → {fs : List Fun} → {g : R → List k.type} →
    Are r E es fs →
    Reading.alike k es = some g → ∃ vs, values fs E = some vs ∧ Standing k (g r) vs
  | [], [], _, _, h => by cases h; exact ⟨[], rfl, trivial⟩
  | e :: es, f :: fs, g, ⟨h, hs⟩, k => by
    rw [Reading.alike] at k
    obtain ⟨a, ha, k⟩ := Option.bind_eq_some_iff.mp k
    obtain ⟨as, has, k⟩ := Option.bind_eq_some_iff.mp k
    cases k
    obtain ⟨v, hv, s⟩ := h.as ha
    obtain ⟨vs, hvs, ss⟩ := Are.alike hs has
    exact ⟨v :: vs, by rw [values, hv, hvs]; rfl, s, ss⟩
  | [], _ :: _, _, h, _ => nomatch h
  | _ :: _, [], _, h, _ => nomatch h

/-- The value of the first name. -/
def first {k : Kind} : (ks : List Kind) → Row (k :: ks) → k.type
  | [], x => x
  | _ :: _, x => x.1

/-- The values of the other names. -/
def rest {k : Kind} : (ks : List Kind) → Row (k :: ks) → Row ks
  | [], _ => ()
  | _ :: _, x => x.2

def join {k : Kind} : (ks : List Kind) → k.type → Row ks → Row (k :: ks)
  | [], a, _ => a
  | _ :: _, a, x => (a, x)

theorem first_join {k : Kind} : (ks : List Kind) → (a : k.type) → (x : Row ks) → first ks
    (join ks a x) = a
  | [], _, _ => rfl
  | _ :: _, _, _ => rfl

theorem rest_join {k : Kind} : (ks : List Kind) → (a : k.type) → (x : Row ks) → rest ks
    (join ks a x) = x
  | [], _, _ => rfl
  | _ :: _, _, _ => rfl

theorem join_eq {k : Kind} : (ks : List Kind) → (x : Row (k :: ks)) → join ks (first ks x)
    (rest ks x) = x
  | [], _ => rfl
  | _ :: _, _ => rfl

/-- A row of the dictionary and the same values in the general language. -/
def Same : (ks : List Kind) → Row ks → List Value → Prop
  | [], _, vs => vs = []
  | k :: ks, x, vs => ∃ v us, vs = v :: us ∧ Stands k (first ks x) v ∧ Same ks (rest ks x) us

theorem Same.eq_iff : {ks : List Kind} → {x y : Row ks} → {vs us : List Value} → Same ks x vs →
    Same ks y us →
    (x = y ↔ vs = us)
  | [], _, _, _, _, h, h' => by cases h; cases h'; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | k :: ks, x, y, _, _, ⟨v, vs, h, a, s⟩, ⟨u, us, h', a', s'⟩ => by
    subst h; subst h'
    rw [List.cons.injEq, ← a.eq_iff a', ← Same.eq_iff s s']
    refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨p, q⟩ => ?_⟩
    rw [← join_eq ks x, ← join_eq ks y, p, q]

theorem Same.length : {ks : List Kind} → {x : Row ks} → {vs : List Value} → Same ks x vs →
    vs.length = ks.length
  | [], _, _, h => by cases h; rfl
  | _ :: _, _, _, ⟨_, _, h, _, s⟩ => by cases h; exact congrArg (· + 1) s.length

theorem key_cons {e : Entry R} {es : List (Entry R)} {k : Kind} : {ks : List Kind} →
    {g : R → Row (k :: ks)} →
    Reading.key (e :: es) (k :: ks) = some g →
    ∃ a as, e.as k = some a ∧ Reading.key es ks = some as ∧ g = fun r => join ks (a r) (as r)
  | [], g, h => by
    cases es with
    | nil => rw [Reading.key] at h; exact ⟨g, fun _ => (), h, rfl, rfl⟩
    | cons e es => simp [Reading.key] at h
  | l :: ks, g, h => by
    have h : (do let f ← e.as k; let g ← Reading.key es (l :: ks); some fun r =>
      (f r, g r)) = some g := by
      cases es <;> exact h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨as, has, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨a, as, ha, has, rfl⟩

/-- The key of a table is the row of its values. -/
theorem Are.key : {es : List (Entry R)} → {fs : List Fun} → {ks : List Kind} → {g : R → Row ks} →
    Are r E es fs →
    Reading.key es ks = some g → ∃ vs, values fs E = some vs ∧ Same ks (g r) vs
  | [], [], [], _, _, h => ⟨[], rfl, rfl⟩
  | [], [], _ :: _, _, _, h => by simp [Reading.key] at h
  | [e], [f], [], _, _, h => by simp [Reading.key] at h
  | _ :: _ :: _, _ :: _, [], _, _, h => by simp [Reading.key] at h
  | _ :: _, _ :: _ :: _, [], _, _, h => by simp [Reading.key] at h
  | e :: es, f :: fs, k :: ks, g, ⟨h, hs⟩, q => by
    obtain ⟨a, as, ha, has, rfl⟩ := key_cons q
    obtain ⟨v, hv, s⟩ := h.as ha
    obtain ⟨vs, hvs, ss⟩ := Are.key hs has
    refine ⟨v :: vs, by rw [values, hv, hvs]; rfl, v, vs, rfl, ?_, ?_⟩
    · rw [first_join]; exact s
    · rw [rest_join]; exact ss
  | [], _ :: _, _, _, h, _ => nomatch h
  | _ :: _, [], _, _, h, _ => nomatch h

theorem tuple_cons {k : Kind} {x : Data} {xs : Items} : {ks : List Kind} → {y : Row (k :: ks)} →
    Reading.tuple (k :: ks) (.cons x xs) = some y →
    ∃ e a as, Reading.constant (R := Unit) x = some e ∧ e.as k = some a ∧
      Reading.tuple ks xs = some as ∧
      y = join ks (a ()) as
  | [], y, h => by
    cases xs with
    | nil =>
      rw [Reading.tuple] at h
      obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact ⟨e, a, (), he, ha, rfl, rfl⟩
    | cons => simp [Reading.tuple] at h
  | l :: ks, y, h => by
    rw [Reading.tuple] at h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨as, has, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨e, a, as, he, ha, has, rfl⟩

/-- A constant in a row of a table. -/
theorem cell_is {x : Data} {e : Entry Unit} (h : Reading.constant x = some e) {xs : Items}
    {vs : List Value}
    (c : cells (.cons x xs) = some vs) : ∃ v us, cells xs = some us ∧ vs = v :: us ∧ Stands e.kind
      (e.value ()) v := by
  unfold Reading.constant at h
  split at h
  · cases h; obtain ⟨us, hu, rfl⟩ := Option.map_eq_some_iff.mp c; exact ⟨_, us, hu, rfl, rfl⟩
  · cases h; obtain ⟨us, hu, rfl⟩ := Option.map_eq_some_iff.mp c; exact ⟨_, us, hu, rfl, rfl⟩
  · split at h
    · contradiction
    · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨us, hu, rfl⟩ := Option.map_eq_some_iff.mp c
      exact ⟨_, us, hu, rfl, _, rfl, hs⟩
  · contradiction

theorem tuple_is : {ks : List Kind} → {xs : Items} → {y : Row ks} → {vs : List Value} →
    Reading.tuple ks xs = some y → cells xs = some vs → Same ks y vs
  | [], .nil, _, _, _, c => by cases c; rfl
  | [], .cons _ _, _, _, h, _ => by simp [Reading.tuple] at h
  | [_], .nil, _, _, h, _ => by simp [Reading.tuple] at h
  | _ :: _ :: _, .nil, _, _, h, _ => by simp [Reading.tuple] at h
  | k :: ks, .cons x xs, y, vs, h, c => by
    obtain ⟨e, a, as, he, ha, has, rfl⟩ := tuple_cons h
    obtain ⟨v, us, hu, rfl, s⟩ := cell_is he c
    refine ⟨v, us, rfl, ?_, ?_⟩
    · rw [first_join]
      obtain ⟨l, f⟩ := e
      unfold Entry.as at ha
      split at ha
      · next hk => cases hk; cases ha; exact s
      · contradiction
    · rw [rest_join]; exact tuple_is has hu

theorem rows_is {ks : List Kind} {y : Row ks} {us : List Value} (s : Same ks y us) :
    {rs : Items} → {ys : List (Row ks)} → {vss : List (List Value)} →
    Reading.each (fun | .list xs => Reading.tuple ks xs | _ => none) rs = some ys →
      rows rs = some vss →
    (y ∈ ys ↔ us ∈ vss)
  | .nil, _, _, h, k => by cases h; cases k; simp
  | .cons x rs, ys, vss, h, k => by
    rw [Reading.each] at h
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs, hzs, rfl⟩ := Option.map_eq_some_iff.mp h
    split at hz
    · next xs =>
      rw [rows] at k
      obtain ⟨vs, hv, k⟩ := Option.bind_eq_some_iff.mp k
      obtain ⟨ws, hw, rfl⟩ := Option.map_eq_some_iff.mp k
      rw [List.mem_cons, List.mem_cons, s.eq_iff (tuple_is hz hv), rows_is s hzs hw]
    · contradiction

/-- A table. -/
theorem tabled {library : List Family} {cs rs : Items} {f : Fun}
    (h : term library e!["table", .list cs, .list rs] = some f) :
    ∃ fs vss, terms library cs = some fs ∧ rows rs = some vss ∧ f = table fs vss := by
  rw [term, ite_eq_right (by decide +kernel), operation, ite_eq_left rfl] at h
  · obtain ⟨fs, hf, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vss, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨fs, vss, hf, hv, rfl⟩

theorem chain_cons {op : Option Value → Option Value → Option Value} {g : Fun} {gs : List Fun}
    {f : Fun}
    (h : chain op (g :: gs) = some f) : f = gs.foldl (fun f g r => op (f r) (g r)) g := by
  cases gs with
  | nil => simp [chain] at h
  | cons => cases h; rfl

variable {library : List Family} {names : List (Nat × Entry R)}

/-- The four comparisons. -/
theorem compared {w : Nat} {a b : Data} {x y e : Entry R} {f : Fun} {test : Int → Int → Bool}
    {exact : Rat → Rat → Bool}
    (known : operators.lookup w = some (binary (strict (compare test exact))))
    (ha : ∀ {g}, term library a = some g → Is r E x g)
      (hb : ∀ {g}, term library b = some g → Is r E y g)
    (hx : ∀ ds, a ≠ .object ds) (h : Reading.compare test x y = some e)
    (k : term library (.list (.cons (.word w) (.cons a (.cons b .nil)))) = some f) : Is r E e f :=
      by
  obtain ⟨g, g', ka, kb, rfl⟩ := applied_two known k hx
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨_, congr (congrArg _ ((ha ka).integer hu)) ((hb kb).integer hv), rfl⟩

mutual
/-- An expression has the same value in both readings. -/
theorem term_is (known : ∀ v e, names.lookup v = some e → Is r E e fun E => E.lookup v) :
    (d : Data) → {e : Entry R} → {f : Fun} → Reading.term names d = some e →
      term library d = some f → Is r E e f
  | d, e, f, h, k => by
    rw [Reading.term.eq_def] at h
    split at h
    · next v => rw [term, ite_eq_left rfl] at k; cases k; exact known v e h
    · next cs rs =>
      obtain ⟨es, hes, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ys, hys, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨fs, vss, hf, hv, rfl⟩ := tabled k
      obtain ⟨vs, hvs, s⟩ := (terms_are known cs hes hf).key hg
      exact ⟨_, congrArg (Option.map _) hvs, congrArg Value.bit
        (decide_eq_decide.mpr (rows_is s hys hv)).symm⟩
    · next x xs =>
      obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨as, has, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨g', gs, hg', hgs, k⟩ := applied rfl k (no_object ha)
      cases k
      obtain ⟨vs, hvs, s⟩ := Are.alike (es := a :: as) (fs := g' :: gs)
        ⟨term_is known x ha hg', terms_are known xs has hgs⟩ hg
      exact ⟨_, congrArg (Option.map _) hvs, congrArg Value.bit (decide_eq_decide.mpr s.nodup).symm⟩
    · next x xs =>
      obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨as, has, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨gs, hgs, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨g', gs', hg', hgs', k⟩ := applied rfl k (no_object ha)
      cases chain_cons k
      exact ⟨_, chained Value.int (fun _ _ => rfl) gs gs' ((term_is known x ha hg').integer hg)
        ((terms_are known xs has hgs').integers hgs), rfl⟩
    · next x xs =>
      obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨as, has, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨gs, hgs, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨g', gs', hg', hgs', k⟩ := applied rfl k (no_object ha)
      cases chain_cons k
      exact ⟨_, chained Value.int (fun _ _ => rfl) gs gs' ((term_is known x ha hg').integer hg)
        ((terms_are known xs has hgs').integers hgs), rfl⟩
    · next x xs =>
      obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨as, has, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨gs, hgs, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨g', gs', hg', hgs', k⟩ := applied rfl k (no_object ha)
      cases chain_cons k
      exact ⟨_, chained Value.bit (by decide) gs gs' ((term_is known x ha hg').bit hg)
        ((terms_are known xs has hgs').bits hgs), rfl⟩
    · next x xs =>
      obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨as, has, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨gs, hgs, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨g', gs', hg', hgs', k⟩ := applied rfl k (no_object ha)
      cases chain_cons k
      exact ⟨_, chained Value.bit (by decide) gs gs' ((term_is known x ha hg').bit hg)
        ((terms_are known xs has hgs').bits hgs), rfl⟩
    · next a b =>
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨g, g', ka, kb, rfl⟩ := applied_two rfl k (no_object hx)
      exact ⟨_, congr (congrArg _ ((term_is known a hx ka).integer hu))
        ((term_is known b hy kb).integer hv), rfl⟩
    · next a m =>
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · next pos =>
        cases h
        obtain ⟨g, g', ka, kb, rfl⟩ := applied_two rfl k (no_object hx)
        rw [term] at kb
        cases kb
        exact ⟨_, (congr (congrArg _ ((term_is known a hx ka).integer hu)) rfl).trans
          (ite_eq_right (show ¬ m = 0 by omega)), rfl⟩
      · contradiction
    · next a b =>
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨g, g', ka, kb, rfl⟩ := applied_two rfl k (no_object hx)
      exact ⟨_, congr (congrArg _ ((term_is known a hx ka).integer hu))
        ((term_is known b hy kb).integer hv),
        congrArg Value.int (Int.min_def _ _)⟩
    · next a b =>
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨g, g', ka, kb, rfl⟩ := applied_two rfl k (no_object hx)
      exact ⟨_, congr (congrArg _ ((term_is known a hx ka).integer hu))
        ((term_is known b hy kb).integer hv),
        congrArg Value.int (Int.max_def _ _)⟩
    · next a =>
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨g, ka, rfl⟩ := applied_one rfl k (no_object hx)
      exact ⟨_, congrArg (·.bind absolute) ((term_is known a hx ka).integer hu), rfl⟩
    · next a =>
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨g, ka, rfl⟩ := applied_one rfl k (no_object hx)
      exact ⟨_, congrArg (·.bind opposite) ((term_is known a hx ka).bit hu), rfl⟩
    · next a b =>
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨g, g', ka, kb, rfl⟩ := applied_two rfl k (no_object hx)
      refine ⟨.bit (!u r || v r), ?_, rfl⟩
      change either ((g E).bind opposite) (g' E) = _
      rw [(term_is known a hx ka).bit hu, (term_is known b hy kb).bit hv]
      cases u r <;> cases v r <;> rfl
    · next c a b =>
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨g, gs, kc, hgs, k⟩ := applied rfl k (no_object hx)
      rw [terms] at hgs
      obtain ⟨g₁, k₁, h₁⟩ := Option.bind_eq_some_iff.mp hgs
      obtain ⟨fs, h₂, e⟩ := Option.map_eq_some_iff.mp h₁
      rw [terms] at h₂
      obtain ⟨g₂, k₂, h₃⟩ := Option.bind_eq_some_iff.mp h₂
      rw [terms] at h₃
      cases h₃
      cases e
      cases k
      have test := (term_is known c hx kc).bit hu
      cases hc : u r with
      | true =>
        obtain ⟨w, hw, s⟩ := term_is known a hy k₁
        rw [hc] at test
        exact ⟨w, by simp only [test]; exact hw, by simp only [hc, ite_true]; exact s⟩
      | false =>
        obtain ⟨w, hw, s⟩ := (term_is known b hz k₂).as hv
        rw [hc] at test
        exact ⟨w, by simp only [test]; exact hw, by simp only [hc]; exact s⟩
    · next a b =>
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨g, g', ka, kb, rfl⟩ := applied_two rfl k (no_object hx)
      obtain ⟨v, hv, s⟩ := term_is known a hx ka
      obtain ⟨w, hw, s'⟩ := (term_is known b hy kb).as hu
      exact ⟨_, congr (congrArg _ hv) hw, congrArg Value.bit
        (decide_eq_decide.mpr (s.eq_iff s')).symm⟩
    · next a b =>
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨g, g', ka, kb, rfl⟩ := applied_two rfl k (no_object hx)
      obtain ⟨v, hv, s⟩ := term_is known a hx ka
      obtain ⟨w, hw, s'⟩ := (term_is known b hy kb).as hu
      refine ⟨_, congr (congrArg _ hv) hw, congrArg Value.bit ?_⟩
      rw [← decide_not]
      exact (decide_eq_decide.mpr (not_congr (s.eq_iff s'))).symm
    · next a b =>
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      exact compared rfl (term_is known a hx) (term_is known b hy) (no_object hx) h k
    · next a b =>
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      exact compared rfl (term_is known a hx) (term_is known b hy) (no_object hx) h k
    · next a b =>
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      exact compared rfl (term_is known a hx) (term_is known b hy) (no_object hx) h k
    · next a b =>
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      exact compared rfl (term_is known a hx) (term_is known b hy) (no_object hx) h k
    · exact constant_is h k
termination_by d => sizeOf d
theorem terms_are (known : ∀ v e, names.lookup v = some e → Is r E e fun E => E.lookup v) :
    (xs : Items) → {es : List (Entry R)} → {fs : List Fun} → Reading.terms names xs = some es →
    terms library xs = some fs → Are r E es fs
  | .nil, _, _, h, k => by rw [Reading.terms] at h; rw [terms] at k; cases h; cases k; trivial
  | .cons x xs, _, _, h, k => by
    rw [Reading.terms] at h
    rw [terms] at k
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨es, hes, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f, hf, k⟩ := Option.bind_eq_some_iff.mp k
    obtain ⟨fs, hfs, rfl⟩ := Option.map_eq_some_iff.mp k
    cases h
    exact ⟨term_is known x he hf, terms_are known xs hes hfs⟩
termination_by xs => sizeOf xs
end

end
/-! ### Two ways to write the same rows -/

section
variable {X Y : Type} {S : X → Y → Prop} {p p' : X → Prop} {q q' : Y → Prop}

/-- `S` relates each thing to one thing only. -/
structure Single (S : X → Y → Prop) : Prop where
  left : ∀ {x x' y}, S x y → S x' y → x = x'
  right : ∀ {x y y'}, S x y → S x y' → y = y'

/-- The rows with the property `p` are written by `S` as the rows with the property `q`. -/
structure Matches (S : X → Y → Prop) (p : X → Prop) (q : Y → Prop) : Prop where
  iff : ∀ {x y}, S x y → (p x ↔ q y)
  left : ∀ x, p x → ∃ y, S x y
  right : ∀ y, q y → ∃ x, S x y

theorem Matches.and (m : Matches S p q) (h : ∀ {x y}, S x y → (p' x ↔ q' y)) :
    Matches S (fun x => p x ∧ p' x) fun y => q y ∧ q' y :=
  ⟨fun s => and_congr (m.iff s) (h s), fun x hx => m.left x hx.1, fun y hy => m.right y hy.1⟩

open Classical in
noncomputable def Matches.reduction [Nonempty X] [Nonempty Y] (m : Matches S p q) (one : Single S) :
    Reduction p q where
  forward x := if h : ∃ y, S x y then h.choose else Classical.choice ‹Nonempty Y›
  inverse y := if h : ∃ x, S x y then h.choose else Classical.choice ‹Nonempty X›
  exact x := by
    constructor
    · intro hx
      have hy := m.left x hx
      have back : ∃ z, S z hy.choose := ⟨x, hy.choose_spec⟩
      rw [dite_eq_left hy, dite_eq_left back]
      exact ⟨(m.iff hy.choose_spec).mp hx, one.left back.choose_spec hy.choose_spec⟩
    · rintro ⟨hq, hx⟩
      have back := m.right _ hq
      rw [dite_eq_left back] at hx
      have := (m.iff back.choose_spec).mpr hq
      rwa [hx] at this
  right y hy := by
    have back := m.right y hy
    have there : ∃ z, S back.choose z := ⟨y, back.choose_spec⟩
    rw [dite_eq_left back, dite_eq_left there]
    exact one.right there.choose_spec back.choose_spec

theorem Matches.exists_iff (m : Matches S p q) : (∃ x, p x) ↔ ∃ y, q y :=
  ⟨fun ⟨x, h⟩ => have ⟨y, s⟩ := m.left x h; ⟨y, (m.iff s).mp h⟩,
    fun ⟨y, h⟩ => have ⟨x, s⟩ := m.right y h; ⟨x, (m.iff s).mpr h⟩⟩

theorem Matches.forall_iff (m : Matches S p q) (h : ∀ {x y}, S x y → (p' x ↔ q' y)) :
    (∀ x, p x → p' x) ↔ ∀ y, q y → q' y :=
  ⟨fun f y hy => have ⟨x, s⟩ := m.right y hy; (h s).mp (f x ((m.iff s).mpr hy)),
    fun f x hx => have ⟨y, s⟩ := m.left x hx; (h s).mpr (f y ((m.iff s).mp hx))⟩

theorem Matches.unique_iff (m : Matches S p q) (one : Single S) :
    (Ask.unique p).coherent ↔ (Ask.unique q).coherent := by
  refine ⟨fun ⟨x, hx, h⟩ => ?_, fun ⟨y, hy, h⟩ => ?_⟩
  · obtain ⟨y, s⟩ := m.left x hx
    refine ⟨y, (m.iff s).mp hx, fun z hz => ?_⟩
    obtain ⟨w, t⟩ := m.right z hz
    exact one.right (h w ((m.iff t).mpr hz) ▸ t) s
  · obtain ⟨x, s⟩ := m.right y hy
    refine ⟨x, (m.iff s).mpr hy, fun z hz => ?_⟩
    obtain ⟨w, t⟩ := m.left z hz
    exact one.left (h w ((m.iff t).mp hz) ▸ t) s

open Classical in
/-- The things in a list that have a property, each of them once. -/
theorem listed (l : List X) : ∃ ys : List X, ys.Nodup ∧ ∀ x, x ∈ ys ↔ x ∈ l ∧ p x := by
  induction l with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨ys, nodup, mem⟩ := ih
    by_cases h : p a ∧ a ∉ ys
    · refine ⟨a :: ys, List.nodup_cons.mpr ⟨h.2, nodup⟩, fun x => ?_⟩
      rw [List.mem_cons, List.mem_cons, mem]
      constructor
      · rintro (rfl | h')
        · exact ⟨.inl rfl, h.1⟩
        · exact ⟨.inr h'.1, h'.2⟩
      · rintro ⟨rfl | h', hx⟩
        · exact .inl rfl
        · exact .inr ⟨h', hx⟩
    · refine ⟨ys, nodup, fun x => ?_⟩
      rw [List.mem_cons, mem]
      refine ⟨fun h' => ⟨.inr h'.1, h'.2⟩, ?_⟩
      rintro ⟨rfl | h', hx⟩
      · exact (mem _).mp (Classical.byContradiction fun no => h ⟨hx, no⟩)
      · exact ⟨h', hx⟩

/-- A finite set has the same shape in both ways to ask for it. -/
theorem classify_iff {l : List X} (all : ∀ x, p x → x ∈ l) (t : Ask.Shape) :
    (Domain.classify p).valid t ↔ (classifySize p).valid t := by
  have many (n : Nat) (f : Fin (n + 2) → X) (inj : Function.Injective f)
    (h : ∀ x, p x ↔ ∃ i, f i = x) :
      ∃ x y, p x ∧ p y ∧ x ≠ y :=
    ⟨f ⟨0, by omega⟩, f ⟨1, by omega⟩, (h _).mpr ⟨_, rfl⟩, (h _).mpr ⟨_, rfl⟩, fun e =>
      by simpa using inj e⟩
  have few (f : Nat → X) (inj : Function.Injective f) (h : ∀ i, p (f i)) : False := by
    have len := List.Nodup.length_le_of_subset (l₁ := (List.range (l.length + 1)).map f) (l₂ := l)
      ((List.nodup_range).map f fun _ _ ne e => ne (inj e)) (by
        intro x hx
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact all _ (h i))
    rw [List.length_map, List.length_range] at len
    omega
  obtain ⟨n, f, inj, h⟩ : ∃ n, (Ask.count p).valid (some n) := by
    obtain ⟨ys, nodup, mem⟩ := listed (p := p) l
    exact ⟨_, Domain.count ⟨p, ys, fun x => (mem x).trans ⟨And.right, fun h => ⟨all x h, h⟩⟩,
      nodup⟩ _ rfl⟩
  have none_of (f : Fin 0 → X) (h : ∀ x, p x ↔ ∃ i, f i = x) : ¬ ∃ x, p x :=
    fun ⟨x, hx⟩ => have ⟨i, _⟩ := (h x).mp hx; i.elim0
  have one_of (f : Fin 1 → X) (h : ∀ x, p x ↔ ∃ i, f i = x) : (Ask.unique p).coherent :=
    ⟨f 0, (h _).mpr ⟨_, rfl⟩, fun y hy => by
      obtain ⟨i, rfl⟩ := (h y).mp hy; rw [Subsingleton.elim i 0]⟩
  constructor
  · intro ok
    refine ⟨some n, ⟨f, inj, h⟩, ?_⟩
    match n, f, inj, h, t, ok with
    | 0, f, _, h, .empty, _ => rfl
    | 0, f, _, h, .singleton, ⟨x, hx, _⟩ | 0, f, _, h, .boundedMany, ⟨x, _, hx, _⟩ =>
      exact absurd ⟨x, hx⟩ (none_of f h)
    | 1, f, _, h, .empty, ok => exact absurd ⟨f 0, (h _).mpr ⟨_, rfl⟩⟩ ok
    | 1, f, _, h, .singleton, _ => rfl
    | 1, f, _, h, .boundedMany, ⟨x, y, hx, hy, ne⟩ =>
      obtain ⟨z, _, only⟩ := one_of f h
      exact absurd ((only x hx).trans (only y hy).symm) ne
    | n + 2, f, _, h, .empty, ok => exact absurd ⟨f ⟨0, by omega⟩, (h _).mpr ⟨_, rfl⟩⟩ ok
    | n + 2, f, inj, h, .singleton, ⟨z, _, only⟩ =>
      obtain ⟨x, y, hx, hy, ne⟩ := many n f inj h
      exact absurd ((only x hx).trans (only y hy).symm) ne
    | n + 2, f, _, h, .boundedMany, _ => rfl
  · rintro ⟨c, hc, rfl⟩
    match c, hc with
    | none, ⟨f, inj, h⟩ => exact (few f inj h).elim
    | some 0, ⟨f, _, h⟩ => exact none_of f h
    | some 1, ⟨f, _, h⟩ => exact one_of f h
    | some (n + 2), ⟨f, inj, h⟩ => exact many n f inj h

end

/-! ### Domains -/

section
variable {library : List Family} {R : Type} {r : R} {E : Env}

theorem constants_are : (xs : Items) → {es : List (Entry R)} → {fs : List Fun} →
    Reading.each Reading.constant xs = some es → terms library xs = some fs → Are r E es fs
  | .nil, _, _, h, k => by rw [Reading.each] at h; rw [terms] at k; cases h; cases k; trivial
  | .cons x xs, _, _, h, k => by
    rw [Reading.each] at h
    rw [terms] at k
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨es, hes, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨f, hf, k⟩ := Option.bind_eq_some_iff.mp k
    obtain ⟨fs, hfs, rfl⟩ := Option.map_eq_some_iff.mp k
    exact ⟨constant_is he hf, constants_are xs hes hfs⟩

theorem values_mem {v : Value} : {fs : List Fun} → {vs : List Value} → values fs E = some vs →
    ((∃ f ∈ fs, f E = some v) ↔ v ∈ vs)
  | [], _, h => by cases h; simp
  | f :: fs, _, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨us, hus, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [List.mem_cons, ← values_mem hus]
    constructor
    · rintro ⟨g, hg, hv⟩
      rcases List.mem_cons.mp hg with rfl | hg
      · exact .inl (Option.some.inj (hv.symm.trans hu))
      · exact .inr ⟨g, hg, hv⟩
    · rintro (rfl | ⟨g, hg, h⟩)
      · exact ⟨f, by simp, hu⟩
      · exact ⟨g, by simp [hg], h⟩

theorem int_is {d : Data} {i : Int} (h : Reading.int d = some i) : d = .int i := by
  unfold Reading.int at h
  split at h
  · cases h; rfl
  · contradiction
  · contradiction

theorem between_iff {i j : Int} {v : Value} :
    Between (some (.int i)) (some (.int j)) v ↔ ∃ t, v = .int t ∧ i ≤ t ∧ t ≤ j := by
  constructor
  · rintro ⟨t, l, h, rfl, hl, hh, a, b⟩
    cases hl; cases hh
    exact ⟨t, rfl, Rat.intCast_le_intCast.mp a, Rat.intCast_le_intCast.mp b⟩
  · rintro ⟨t, rfl, a, b⟩
    exact ⟨t, i, j, rfl, rfl, rfl, Rat.intCast_le_intCast.mpr a, Rat.intCast_le_intCast.mpr b⟩

theorem between_mem {i j x : Int} (a : i ≤ x) (b : x ≤ j) :
    x ∈ (List.range (j - i + 1).toNat).map fun (t : Nat) => i + (t : Int) :=
  List.mem_map.mpr ⟨(x - i).toNat, List.mem_range.mpr (by omega), by omega⟩

/-- A name has the same values in both readings. -/
theorem choice_is {n : Nat} {d : Data} {a : Choice} {D : Env → Value → Prop}
    (h : Reading.choice n d = some a)
    (k : domain library d = some D) (r : Env) :
    a.name = n ∧ Matches (Stands a.kind) a.holds (D r) ∧ ∃ l : List a.kind.type, ∀ x, a.holds x →
      x ∈ l := by
  unfold Reading.choice at h
  split at h
  · cases h
    rw [domain] at k
    obtain ⟨fs, hf, rfl⟩ := Option.map_eq_some_iff.mp k
    rw [terms] at hf
    cases hf
    exact ⟨rfl, ⟨fun _ => by simp, fun _ h => (List.not_mem_nil h).elim, fun _ ⟨_, h, _⟩ =>
      (List.not_mem_nil h).elim⟩,
      [], fun _ h => h⟩
  · next x xs =>
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨es, hes, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [domain] at k
    obtain ⟨fs, hf, rfl⟩ := Option.map_eq_some_iff.mp k
    obtain ⟨vs, hvs, s⟩ := (constants_are (r := ()) (E := r) _ hes hf).alike hg
    refine ⟨rfl, ⟨fun {x v} a => (Standing.mem a s).trans (values_mem hvs).symm, fun x hx => ?_,
      fun v hv => ?_⟩,
      g (), fun _ h => h⟩
    · obtain ⟨v, _, a⟩ := s.left x hx; exact ⟨v, a⟩
    · obtain ⟨x, _, a⟩ := s.right v ((values_mem hvs).mp hv); exact ⟨x, a⟩
  · next fs =>
    split at h
    · next a b hr =>
      obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.mp h
      cases int_is hi
      cases int_is hj
      split at h
      · next one =>
        cases h
        obtain ⟨m, x, rfl⟩ : ∃ m x, fs = .cons m x .nil := by
          cases fs with
          | nil => simp [Fields.length] at one
          | cons m x fs =>
            cases fs with
            | nil => exact ⟨m, x, rfl⟩
            | cons => simp [Fields.length] at one
        rw [Fields.get] at hr
        split at hr
        · next hm =>
          subst hm
          cases hr
          rw [domain, ite_eq_left rfl, terms, terms, terms, term, term] at k
          cases k
          refine ⟨rfl, ⟨fun {x v} s => ?_, fun x _ => ⟨.int x, rfl⟩, fun v hv => ?_⟩,
            _, fun x hx => between_mem hx.1 hx.2⟩
          · cases s
            refine Iff.trans ?_ between_iff.symm
            exact ⟨fun h => ⟨x, rfl, h.1, h.2⟩, fun ⟨t, e, h⟩ => by cases e; exact h⟩
          · obtain ⟨t, rfl, _⟩ := between_iff.mp hv
            exact ⟨t, rfl⟩
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-! ### Rows -/

/-- The row `x` and the environment `y` give the names the same values. -/
def Written (ns : List Nat) (ks : List Kind) (x : Row ks) (y : Env) : Prop :=
  ∃ vs, Same ks x vs ∧ y = ns.zip vs

theorem Written.nil {ns : List Nat} {x : Row []} {y : Env} (h : Written ns [] x y) : y = [] := by
  obtain ⟨_, rfl, rfl⟩ := h
  cases ns <;> rfl

theorem written_cons {n : Nat} {ns : List Nat} {k : Kind} {ks : List Kind} {x : Row (k :: ks)}
    {y : Env} :
    Written (n :: ns) (k :: ks) x y ↔
      ∃ v z, y = (n, v) :: z ∧ Stands k (first ks x) v ∧ Written ns ks (rest ks x) z := by
  constructor
  · rintro ⟨_, ⟨v, us, rfl, a, s⟩, rfl⟩
    exact ⟨v, _, rfl, a, us, s, rfl⟩
  · rintro ⟨v, _, rfl, a, us, s, rfl⟩
    exact ⟨v :: us, ⟨v, us, rfl, a, s⟩, rfl⟩

theorem zip_inj : {ns : List Nat} → {vs us : List Value} → vs.length = ns.length →
    us.length = ns.length →
    ns.zip vs = ns.zip us → vs = us
  | [], [], [], _, _, _ => rfl
  | _ :: _, _ :: _, _ :: _, h, h', e => by
    simp only [List.zip_cons_cons, List.cons.injEq, Prod.mk.injEq, true_and] at e
    rw [e.1, zip_inj (Nat.succ.inj h) (Nat.succ.inj h') e.2]

theorem written_single {ns : List Nat} {ks : List Kind} (h : ns.length = ks.length) : Single
    (Written ns ks) where
  left := fun ⟨_, a, e⟩ ⟨_, b, e'⟩ =>
    (a.eq_iff b).mpr (zip_inj (a.length.trans h.symm) (b.length.trans h.symm) (e.symm.trans e'))
  right := fun ⟨_, a, e⟩ ⟨_, b, e'⟩ => by rw [e, e', (a.eq_iff b).mp rfl]

theorem within_cons {a : Choice} : {as : List Choice} → {x : Row ((a :: as).map (·.kind))} →
    (Reading.within (a :: as) x ↔ a.holds (first _ x) ∧ Reading.within as (rest _ x))
  | [], _ => ⟨fun h => ⟨h, List.mem_singleton.mpr rfl⟩, fun h => h.1⟩
  | _ :: _, _ => Iff.rfl

/-- The same rows are in the domains. -/
theorem within_is (r : Env) : (ds : Fields) → {as : List Choice} → {row : Env → Env → Prop} →
    Reading.choices ds = some as → frame library ds = some row →
    as.map (·.name) = Fields.names ds ∧
    Matches (Written (Fields.names ds) (as.map (·.kind))) (Reading.within as) (row r) ∧
    ∃ l : List (Row (as.map (·.kind))), ∀ x, Reading.within as x → x ∈ l
  | .nil, _, _, h, k => by
    rw [Reading.choices] at h
    rw [frame] at k
    cases h; cases k
    exact ⟨rfl, ⟨fun s => ⟨fun _ => s.nil, fun _ => List.mem_singleton.mpr rfl⟩, fun _ _ =>
      ⟨[], [], rfl, rfl⟩,
      fun y h => ⟨(), [], rfl, h⟩⟩, [()], fun _ h => h⟩
  | .cons n d ds, _, _, h, k => by
    rw [Reading.choices] at h
    rw [frame] at k
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨as, has, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨D, hD, k⟩ := Option.bind_eq_some_iff.mp k
    obtain ⟨row, hrow, rfl⟩ := Option.map_eq_some_iff.mp k
    cases h
    obtain ⟨hn, m, l, hl⟩ := choice_is ha hD r
    obtain ⟨hns, ms, ls, hls⟩ := within_is r ds has hrow
    refine ⟨by rw [List.map_cons, hn, hns, Fields.names],
      ⟨fun s => ?_, fun x hx => ?_, fun y hy => ?_⟩,
      l.flatMap fun a => ls.map (join _ a), fun x hx => ?_⟩
    · obtain ⟨v, z, rfl, s, t⟩ := written_cons.mp s
      refine within_cons.trans ((and_congr (m.iff s) (ms.iff t)).trans ?_)
      constructor
      · exact fun h => ⟨v, z, rfl, h⟩
      · rintro ⟨u, w, e, h⟩; cases e; exact h
    · obtain ⟨h, hs⟩ := within_cons.mp hx
      obtain ⟨v, s⟩ := m.left _ h
      obtain ⟨z, t⟩ := ms.left _ hs
      exact ⟨_, written_cons.mpr ⟨v, z, rfl, s, t⟩⟩
    · obtain ⟨v, z, rfl, h, hs⟩ := hy
      obtain ⟨x, s⟩ := m.right _ h
      obtain ⟨xs, t⟩ := ms.right _ hs
      refine ⟨join _ x xs, written_cons.mpr ⟨v, z, rfl, ?_, ?_⟩⟩
      · rw [first_join]; exact s
      · rw [rest_join]; exact t
    · obtain ⟨h, hs⟩ := within_cons.mp hx
      exact List.mem_flatMap.mpr ⟨_, hl _ h, List.mem_map.mpr ⟨_, hls _ hs, join_eq _ x⟩⟩

theorem coordinates_cons {n : Nat} {k : Kind} : {ns : List Nat} → {ks : List Kind} →
    (f : R → Row (k :: ks)) →
    Reading.coordinates (n :: ns) (k :: ks) f =
      (n, ⟨k, fun r => first ks (f r)⟩) :: Reading.coordinates ns ks fun r => rest ks (f r)
  | [], [], _ => rfl
  | _ :: _, [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, _ :: _, _ => rfl

/-- A name has the same value in both readings. -/
theorem names_are : {ns : List Nat} → {ks : List Kind} → {f : R → Row ks} → {y : Env} →
    Written ns ks (f r) y →
    ∀ v e, (Reading.coordinates ns ks f).lookup v = some e → Is r y e fun y => y.lookup v
  | [], ks, f, _, _, v, e, h => by
    have : Reading.coordinates [] ks f = [] := by cases ks with | nil => rfl | cons _ ks =>
      cases ks <;> rfl
    rw [this] at h; contradiction
  | n :: ns, [], f, _, _, v, e, h => by
    rw [show Reading.coordinates (n :: ns) [] f = [] from rfl] at h; contradiction
  | n :: ns, k :: ks, f, _, s, v, e, h => by
    obtain ⟨u, z, rfl, a, t⟩ := written_cons.mp s
    rw [coordinates_cons, List.lookup_cons] at h
    unfold Is
    simp only [List.lookup_cons]
    cases hv : v == n with
    | true => rw [hv] at h; cases h; exact ⟨u, rfl, a⟩
    | false => rw [hv] at h; exact names_are t v e h

end

/-! ### Questions -/

theorem row_nonempty : (ks : List Kind) → Nonempty (Row ks)
  | [] => ⟨()⟩
  | k :: ks =>
    have ⟨x⟩ := row_nonempty ks
    ⟨join ks (match k with | .integer => (0 : Int) | .bit => false | .label => "") x⟩

/-- The same answer to a request. `S` says which rows are the same. -/
def Answers {X Y : Type} (S : X → Y → Prop) : (a : Request) → Replies X a → Replies Y a → Prop
  | .all, s, t => (∀ x, s x → ∃ y, S x y ∧ t y) ∧ ∀ y, t y → ∃ x, S x y ∧ s x
  | .count, m, n => m = n
  | .classify, s, t => s = t
  | .prove _, _, _ => True
  | .one, x, y | .unique, x, y | .min _, x, y | .max _, x, y => S x y

variable {library : List Family}

/-- A cost of the dictionary is the only number of the general cost. -/
theorem cost_is {R : Type} {r : R} {E : Env} {names : List (Nat × Entry R)}
    (known : ∀ v e, names.lookup v = some e → Is r E e fun E => E.lookup v) {c : Data}
      {e : Entry R} {g : R → Int}
    {f : Env → Option (List Rat)} (h : Reading.term names c = some e) (hg : e.integer = some g)
    (k : General.cost library c = some f) : f E = some [(g r : Rat)] := by
  unfold General.cost at k
  split at k
  · rw [Reading.term.eq_def] at h
    simp [Reading.constant] at h
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp k
    simp only [values, (term_is known c h ht).integer hg]
    rfl

theorem costs_le {i j : Int} : ([(i : Rat)] ≤ [(j : Rat)]) ↔ i ≤ j := by
  rw [List.cons_le_cons_iff, Rat.intCast_lt_intCast, Rat.intCast_inj]
  simp only [List.le_refl, and_true]
  omega

/-- If both sides order the costs in the same way, the rows with the least cost match. -/
theorem Matches.least {X Y α β : Type} [LE α] [LE β] {S : X → Y → Prop} {p : X → Prop}
    {q : Y → Prop} {g : X → α}
    {h : Y → β} (m : Matches S p q) (order : ∀ {x x' y y'}, S x y → S x' y' →
      (g x ≤ g x' ↔ h y ≤ h y')) :
    Matches S (fun x => p x ∧ ∀ z, p z → g x ≤ g z) fun y => q y ∧ ∀ z, q z → h y ≤ h z :=
  m.and fun s => m.forall_iff fun t => order s t

theorem Matches.greatest {X Y α β : Type} [LE α] [LE β] {S : X → Y → Prop} {p : X → Prop}
    {q : Y → Prop} {g : X → α}
    {h : Y → β} (m : Matches S p q) (order : ∀ {x x' y y'}, S x y → S x' y' →
      (g x ≤ g x' ↔ h y ≤ h y')) :
    Matches S (fun x => p x ∧ ∀ z, p z → g z ≤ g x) fun y => q y ∧ ∀ z, q z → h z ≤ h y :=
  m.and fun s => m.forall_iff fun t => order t s

theorem all_iff {X Y : Type} {S : X → Y → Prop} {p s : X → Prop} {q t : Y → Prop} (one : Single S)
    (m : Matches S p q) (h : ∀ x, s x → ∃ y, S x y ∧ t y) (h' : ∀ y, t y → ∃ x, S x y ∧ s x) :
    (∀ x, s x ↔ p x) ↔ ∀ y, t y ↔ q y := by
  refine ⟨fun k y => ⟨fun hy => ?_, fun hy => ?_⟩, fun k x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨x, a, hx⟩ := h' y hy
    exact (m.iff a).mp ((k x).mp hx)
  · obtain ⟨x, a⟩ := m.right y hy
    obtain ⟨z, b, hz⟩ := h x ((k x).mpr ((m.iff a).mpr hy))
    rwa [one.right a b]
  · obtain ⟨y, a, hy⟩ := h x hx
    exact (m.iff a).mpr ((k y).mp hy)
  · obtain ⟨y, a⟩ := m.left x hx
    obtain ⟨z, b, hz⟩ := h' y ((k y).mpr ((m.iff a).mp hx))
    rwa [one.left a b]

/-- The kinds of the names, and where to find their values in a row. -/
abbrev kinds (as : List Choice) : List Kind := as.map (·.kind)
abbrev places (as : List Choice) : List (Nat × Entry (Row (kinds as))) :=
  Reading.coordinates (as.map (·.name)) (kinds as) fun r => r

/-- The dictionary and the general language ask the same question, if both can read it. The
names have the same values in the rows of both, the same rows are solutions, and the same
answers are correct. The question has no parameters. -/
theorem agreement {ds : Fields} {rule : Data} {a : Request} {R : Reference}
    {n : Meaning Env (Reply a)}
    (old : Reading.domains ⟨.named ds, rule, a⟩ = some R)
    (new : General.meaning library ⟨.named ds, rule, a⟩ = some n) :
    ∃ (ks : List Kind) (m : Meaning (Row ks) (Replies (Row ks) a)),
      R = ⟨Row ks, Replies (Row ks) a, m⟩ ∧
      Single (Written (Fields.names ds) ks) ∧ Matches
        (Written (Fields.names ds) ks) m.inScope n.inScope ∧ Matches
        (Written (Fields.names ds) ks) m.feasible n.feasible ∧
      (m.problem.coherent ↔ n.problem.coherent) ∧
      ∀ x y, Answers (Written (Fields.names ds) ks) a x y →
        (m.problem.valid x ↔ n.problem.valid y) := by
  obtain ⟨as, has, old⟩ := Option.bind_eq_some_iff.mp old
  dsimp only at old
  split at old
  case isFalse => contradiction
  obtain ⟨p, hp, old⟩ := Option.bind_eq_some_iff.mp old
  obtain ⟨p, hb, rfl⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨e, he, hb⟩ := Option.bind_eq_some_iff.mp hb
  unfold General.meaning at new
  dsimp only at new
  split at new
  case isFalse => contradiction
  obtain ⟨row, hrow, new⟩ := Option.bind_eq_some_iff.mp new
  obtain ⟨f, hf, new⟩ := Option.bind_eq_some_iff.mp new
  have scope (y : Env) := within_is (library := library) y ds has hrow
  have hns := (scope []).1
  have size : (Fields.names ds).length = (kinds as).length := by rw
    [← hns, List.length_map, List.length_map]
  have single := written_single size
  have rows : Matches (Written (Fields.names ds) (kinds as)) (Reading.within as) fun y => row y y :=
    ⟨fun s => (scope _).2.1.iff s, (scope []).2.1.left, fun y => (scope y).2.1.right y⟩
  obtain ⟨l, hl⟩ := (scope []).2.2
  have known {x : Row (kinds as)} {y : Env} (s : Written (Fields.names ds) (kinds as) x y) :
      ∀ v e, (places as).lookup v = some e →
        Is x y e fun y => y.lookup v := by
    unfold places; rw [hns]; exact names_are (f := fun r => r) s
  have test {d : Data} {e : Entry (Row (kinds as))} {t : Row (kinds as) → Bool} {f : Fun}
      (he : Reading.term (places as) d = some e)
      (ht : e.bit = some t) (hf : term library d = some f) {x : Row (kinds as)} {y : Env}
      (s : Written (Fields.names ds) (kinds as) x y) : t x = true ↔ f y = some (.bit true) := by
    rw [(term_is (known s) d he hf).bit ht]; simp
  have both := rows.and (test he hb hf)
  have cost {c : Data} {g : Row (kinds as) → Int} {F : Env → Option (List Rat)}
      (hc : (Reading.term (places as) c).bind Entry.integer = some g)
      (hF : General.cost library c = some F) {x : Row (kinds as)} {y : Env}
      (s : Written (Fields.names ds) (kinds as) x y) : F y = some [(g x : Rat)] :=
    have ⟨_, hk, hg⟩ := Option.bind_eq_some_iff.mp hc
    cost_is (known s) hk hg hF
  have order {c : Data} {g : Row (kinds as) → Int} {F : Env → Option (List Rat)}
      (hc : (Reading.term (places as) c).bind Entry.integer = some g)
      (hF : General.cost library c = some F) {x x' : Row (kinds as)} {y y' : Env}
      (s : Written (Fields.names ds) (kinds as) x y)
        (t : Written (Fields.names ds) (kinds as) x' y') :
      g x ≤ g x' ↔ (F y).getD [] ≤ (F y').getD [] := by
    rw [cost hc hF s, cost hc hF t]; exact costs_le.symm
  have able {c : Data} {g : Row (kinds as) → Int} {F : Env → Option (List Rat)}
      (hc : (Reading.term (places as) c).bind Entry.integer = some g)
      (hF : General.cost library c = some F) :=
    rows.and fun s => (test he hb hf s).trans
      (iff_self_and.mpr fun _ => show (F _).isSome = true by rw [cost hc hF s]; rfl)
  have : Nonempty (Row (kinds as)) := row_nonempty _
  have : Nonempty Env := ⟨[]⟩
  cases a with
  | one =>
    cases old; cases new
    exact ⟨_, _, rfl, single, rows, both, both.exists_iff, fun _ _ s => both.iff s⟩
  | unique =>
    cases old; cases new
    exact ⟨_, _, rfl, single, rows, both, both.unique_iff single, fun _ _ s => both.iff s⟩
  | all =>
    cases old; cases new
    exact ⟨_, _, rfl, single, rows, both, Iff.rfl, fun _ _ ⟨h, h'⟩ => all_iff single both h h'⟩
  | count =>
    cases old; cases new
    refine ⟨_, _, rfl, single, rows, both, Iff.rfl, fun c _ h => ?_⟩
    cases h
    exact (both.reduction single).count_iff c
  | classify =>
    cases old; cases new
    refine ⟨_, _, rfl, single, rows, both, Iff.rfl, fun t _ h => ?_⟩
    cases h
    refine (classify_iff (l := l) (fun x h => hl x h.1) t).trans ?_
    exact exists_congr fun c => and_congr_left fun _ => (both.reduction single).count_iff c
  | min c =>
    obtain ⟨g, hc, old⟩ := Option.map_eq_some_iff.mp old
    obtain ⟨F, hF, new⟩ := Option.map_eq_some_iff.mp new
    cases old; cases new
    have best := (able hc hF).least (order hc hF)
    exact ⟨_, _, rfl, single, rows, able hc hF, best.exists_iff, fun _ _ s => best.iff s⟩
  | max c =>
    obtain ⟨g, hc, old⟩ := Option.map_eq_some_iff.mp old
    obtain ⟨F, hF, new⟩ := Option.map_eq_some_iff.mp new
    cases old; cases new
    have best := (able hc hF).greatest (order hc hF)
    have left := Ask.greatest_iff (fun x => Reading.within as x ∧ p x = true) g
    have right := Ask.greatest_iff (fun y => row y y ∧ f y = some (.bit true) ∧ (F y).isSome = true)
      fun y => (F y).getD []
    exact ⟨_, _, rfl, single, rows, able hc hF, (exists_congr left).trans
      (best.exists_iff.trans (exists_congr right).symm),
      fun x y s => (left x).trans ((best.iff (show Written _ _ x y from s)).trans (right y).symm)⟩
  | prove c =>
    obtain ⟨g, hc, old⟩ := Option.map_eq_some_iff.mp old
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨k, hk, hg⟩ := Option.bind_eq_some_iff.mp hg
    obtain ⟨F, hF, new⟩ := Option.map_eq_some_iff.mp new
    cases old; cases new
    have claim := both.forall_iff (test hk hg hF)
    exact ⟨_, _, rfl, single, rows, both, claim, fun _ _ _ => claim⟩

end Problema.Agree
