import Problema.Walk
/-!
The value of an expression depends only on the names that it mentions. The search needs
this to know when it can test a condition and when it can list the values of a name.
-/

namespace Problema.General

theorem of_lookup {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} :
    {xs : List (α × β)} → xs.lookup k = some v → (k, v) ∈ xs
  | [], h => nomatch h
  | (a, w) :: xs, h => by
    rw [List.lookup] at h
    split at h
    · next e => cases h; exact eq_of_beq e ▸ .head _
    · exact .tail _ (of_lookup h)

theorem lookup_pair {α β : Type} {R : α → β → Prop} : (l : List (Nat × α)) → (m : List (Nat × β)) →
    l.map Prod.fst = m.map Prod.fst → (∀ p ∈ l.zip m, R p.1.2 p.2.2) → {w : Nat} → {a : α} →
    l.lookup w = some a → ∃ b, m.lookup w = some b ∧ R a b
  | (n, a) :: l, (k, b) :: m, h, all, w, c, e => by
    obtain ⟨rfl, h'⟩ := List.cons.inj h
    dsimp only [List.lookup] at e ⊢
    cases hw : w == n with
    | true => rw [hw] at e; cases e; exact ⟨b, rfl, all _ (.head _)⟩
    | false => rw [hw] at e; exact lookup_pair l m h' (fun p hp => all p (.tail _ hp)) e

theorem values_agree {a b : Env} : (fs : List Fun) → (∀ f ∈ fs, f a = f b) →
    values fs a = values fs b
  | [], _ => rfl
  | f :: fs, h => by
    rw [values, values, h f (.head _), values_agree fs fun g hg => h g (.tail _ hg)]

/-- The value of an operator depends only on the values of its arguments. -/
def Local (op : List Fun → Option Fun) : Prop :=
  ∀ fs f, op fs = some f → ∀ a b : Env, (∀ g ∈ fs, g a = g b) → f a = f b

theorem unary_local (op) : Local (unary op) := by
  intro fs f h a b e
  unfold unary at h
  split at h
  · cases h; simp only [e _ (.head _)]
  · contradiction

theorem binary_local (op) : Local (binary op) := by
  intro fs f h a b e
  unfold binary at h
  split at h
  · cases h; simp only [e _ (.head _), e _ (.tail _ (.head _))]
  · contradiction

theorem fold_agree (op : Option Value → Option Value → Option Value) {a b : Env} :
    (fs : List Fun) → (f : Fun) → f a = f b → (∀ g ∈ fs, g a = g b) →
    fs.foldl (fun f g r => op (f r) (g r)) f a = fs.foldl (fun f g r => op (f r) (g r)) f b
  | [], _, h, _ => h
  | g :: fs, f, h, e => by
    rw [List.foldl_cons]
    exact fold_agree op fs _ (by simp only [h, e g (.head _)]) fun k hk => e k (.tail _ hk)

theorem chain_local (op) : Local (chain op) := by
  intro fs f h a b e
  unfold chain at h
  split at h
  · cases h
    exact fold_agree op _ _ (e _ (.head _)) fun k hk => e k (.tail _ hk)
  · contradiction

theorem select_local : Local select := by
  intro fs f h a b e
  unfold select at h
  split at h
  · cases h
    simp only [e _ (.head _), e _ (.tail _ (.head _)), e _ (.tail _ (.tail _ (.head _)))]
  · contradiction

theorem guard_local : Local guard := by
  intro fs f h a b e
  unfold guard at h
  split at h
  · cases h; simp only [e _ (.head _), e _ (.tail _ (.head _))]
  · contradiction

theorem distinct_local : Local distinct := by
  intro fs f h a b e
  cases h
  simp only [values_agree fs e]

theorem operators_local {w : Nat} {op} (h : operators.lookup w = some op) : Local op := by
  have all : ∀ p ∈ operators, Local p.2 := by
    simp only [operators, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      unary_local, binary_local, chain_local, select_local, guard_local, distinct_local, and_true]
  exact all _ (of_lookup h)

mutual
theorem point_agree {a b : Env} : (d : Data) → Agree (pointers d) a b → point a d = point b d
  | .word w, h => by
    rw [pointers] at h
    rw [point, point]
    split
    · next n e => rw [e] at h; rw [h n (by simp)]
    · rfl
  | .list xs, h => by rw [pointers] at h; rw [point, point, pointOf_agree xs h]
  | .object fs, h => by rw [pointers] at h; rw [point, point, pointIn_agree fs h]
  | .int _, _ => rfl
  | .bool _, _ => rfl
theorem pointOf_agree {a b : Env} : (xs : Items) → Agree (pointersOf xs) a b →
    pointOf a xs = pointOf b xs
  | .nil, _ => rfl
  | .cons x xs, h => by
    rw [pointersOf] at h
    rw [pointOf, pointOf, point_agree x h.left, pointOf_agree xs h.right]
theorem pointIn_agree {a b : Env} : (fs : Fields) → Agree (pointersIn fs) a b →
    pointIn a fs = pointIn b fs
  | .nil, _ => rfl
  | .cons n x fs, h => by
    rw [pointersIn] at h
    rw [pointIn, pointIn, point_agree x h.left, pointIn_agree fs h.right]
end

theorem reply_agree {fs : Fields} {a b : Env} (h : Agree (pointersIn fs) a b) :
    reply fs a = reply fs b := by
  rw [reply, reply, pointIn_agree fs h]

/-- A question of the dictionary is not filled in like the arguments of a family. -/
theorem asked_fills {xs : Items} {fs : Fields} (h : asked xs = some fs) (r : Env) :
    fills r xs = some xs := by
  unfold asked at h
  split at h
  · simp [fills, fill]
  · contradiction

mutual
theorem fill_agree {a b : Env} : (d : Data) → Agree (mentions d) a b → fill a d = fill b d
  | .list xs, h => by
    rw [mentions] at h
    rw [fill, fill]
    split
    · next n e => rw [e] at h; rw [h n (.head _)]
    · next e =>
      rw [e] at h
      dsimp only at h
      split at h
      · next fs e => rw [asked_fills e, asked_fills e]
      · rw [fills_agree xs h]
  | .word _, _ => rfl
  | .int _, _ => rfl
  | .bool _, _ => rfl
  | .object _, _ => rfl
theorem fills_agree {a b : Env} : (xs : Items) → Agree (mentioned xs) a b → fills a xs = fills b xs
  | .nil, _ => rfl
  | .cons x xs, h => by
    rw [mentioned] at h
    rw [fills, fills, fill_agree x h.left, fills_agree xs h.right]
end

theorem results_agree {read} {xs : Items} {f} (h : results read xs = some f) {a b : Env}
    (e : Agree (mentioned xs) a b) : f a = f b := by
  unfold results at h
  split at h
  · obtain ⟨vs, -, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  · cases h; simp only [fills_agree xs e]

theorem solutions_agree {row : Env → Env → Prop} {rule : Fun} {a b : Env}
    (hr : ∀ x, row (x ++ a) x = row (x ++ b) x) (hf : ∀ x, rule (x ++ a) = rule (x ++ b)) :
    solutions row rule a = solutions row rule b := by
  funext x
  simp only [solutions, hr, hf]

theorem ask_agree {w : Nat} {row : Env → Env → Prop} {fs : List Fun} {f : Fun}
    (h : ask w row fs = some f) {a b : Env}
    (hr : ∀ x, row (x ++ a) x = row (x ++ b) x)
    (hf : ∀ g ∈ fs, ∀ x : Env, g (x ++ a) = g (x ++ b)) : f a = f b := by
  unfold ask at h
  split at h
  · obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [solutions_agree hr (hf _ (.head _))]
  · next rule e es =>
    split at h
    · cases h
      have same (x : Env) : tuple (e :: es) (x ++ a) = tuple (e :: es) (x ++ b) := by
        rw [tuple, tuple, values_agree _ fun g m => hf g (.tail _ m) x]
      simp only [solutions_agree hr (hf _ (.head _)), same]
    · split at h
      · obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [solutions_agree hr (hf _ (.head _)), hf _ (.tail _ (.head _))]
      · contradiction
  · contradiction

/-- The names in an operation. -/
def mentionedBy (w : Nat) (xs : Items) : List Nat :=
  match asked (.cons (.word w) xs) with
  | some fs => pointersIn fs
  | none => mentioned xs

theorem mentions_operation {w : Nat} (hw : w ≠ w!"var") (xs : Items) :
    mentions (.list (.cons (.word w) xs)) = mentionedBy w xs := by
  have : name (.cons (.word w) xs) = none := by
    unfold name
    split <;> simp_all
  rw [mentions, this, mentionedBy]
  cases asked (.cons (.word w) xs) with
  | none => simp [mentioned, mentions]
  | some fs => rfl

theorem mentionedBy_plain {w : Nat} {x : Data} {xs : Items} (hx : ∀ ds, x ≠ .object ds) :
    mentionedBy w (.cons x xs) = mentioned (.cons x xs) := by
  have : asked (.cons (.word w) (.cons x xs)) = none := by
    unfold asked
    split
    · next fs e => cases e; exact absurd rfl (hx fs)
    · rfl
  rw [mentionedBy, this]

theorem mentionedBy_inner {w : Nat} (hw : w ≠ w!"answer") {ds : Fields} {xs : Items} :
    mentionedBy w (.cons (.object ds) xs) = mentioned (.cons (.object ds) xs) := by
  have : asked (.cons (.word w) (.cons (.object ds) xs)) = none := by
    unfold asked
    split
    · next e => cases e; exact ite_eq_right hw
    · rfl
  rw [mentionedBy, this]

theorem unknown_agree {xs : Items} {f : Fun} (h : unknown xs = some f) {a b : Env}
    (e : Agree (mentions (.list (.cons (.word w!"var") xs))) a b) : f a = f b := by
  unfold unknown at h
  split at h
  · cases h
    exact e _ (by simp [mentions, name])
  · contradiction

theorem table_agree {fs : List Fun} (rs) {a b : Env} (e : ∀ f ∈ fs, f a = f b) :
    table fs rs a = table fs rs b := by
  simp only [table, values_agree fs e]

variable {library : List Family}

/-- The names in the entries of a list are names in the list. -/
theorem Agree.entries {es : Items} {a b : Env} (h : Agree (mentions (.list es)) a b)
    (plain : asked es = none) : Agree (mentioned es) a b := by
  rw [mentions] at h
  split at h
  · next n e =>
    unfold name at e
    split at e
    · simp [Agree, mentioned, mentions]
    · contradiction
  · rw [plain] at h; exact h

/-- Expressions do not look like a question of the dictionary. -/
theorem asked_terms {es : Items} {fs : List Fun} (h : terms library es = some fs) :
    asked es = none := by
  unfold asked
  split
  · simp [terms, term] at h
  · rfl

/-- The operations whose first argument does not declare names. -/
theorem plain_agree {w : Nat} (x : Data) {xs : Items} {f : Fun}
    (h : operation library w (.cons x xs) = some f) (hx : ∀ ds, x ≠ .object ds) {a b : Env}
      (e : Agree (mentioned (.cons x xs)) a b)
    (one : ∀ {f}, term library x = some f → Agree (mentions x) a b → f a = f b)
    (many : ∀ {fs}, terms library xs = some fs → Agree (mentioned xs) a b → ∀ f ∈ fs, f a = f b)
    (row : ∀ es, x = .list es → ∀ {fs}, terms library es = some fs → Agree (mentioned es) a b →
      ∀ f ∈ fs, f a = f b) : f a = f b := by
  rw [operation.eq_def] at h
  split at h
  · contradiction
  · next ds _ he => cases he; exact absurd rfl (hx ds)
  · next y ys _ he =>
    cases he
    rw [mentioned] at e
    split at h
    · split at h
      · obtain ⟨fs, hf, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨rs, -, rfl⟩ := Option.map_eq_some_iff.mp h
        exact table_agree rs (row _ rfl hf (e.left.entries (asked_terms hf)))
      · contradiction
    · split at h
      · next op ho =>
        obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨fs, hf, h⟩ := Option.bind_eq_some_iff.mp h
        refine operators_local ho _ _ h a b fun k hk => ?_
        rcases List.mem_cons.mp hk with rfl | hk
        · exact one hg e.left
        · exact many hf e.right k hk
      · obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨fs, hf, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [values_agree (g :: fs) (List.forall_mem_cons.mpr
          ⟨one hg e.left, many hf e.right⟩)]
      · obtain ⟨F, -, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨vs, hv, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [results_agree hv (mentioned.eq_2 _ _ ▸ e)]

theorem source_mentions {xs ys : Items} {F : Family} (h : source library xs = some (F, ys)) :
    mentioned xs = mentioned ys := by
  unfold source at h
  split at h
  · obtain ⟨G, -, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    simp [mentioned, mentions]
  · contradiction

theorem asked_axes {xs : Items} {Ds} (h : axes library xs = some Ds) : asked xs = none := by
  unfold asked
  split
  · split
    · next hw => subst hw; simp [axes, domain] at h
    · rfl
  · rfl

theorem across_agree {a b : Env} : (Ds : List (Env → Value → Prop)) → (∀ D ∈ Ds, D a = D b) →
    ∀ m, Across Ds a m ↔ Across Ds b m
  | [], _, [] | [], _, _ :: _ | _ :: _, _, [] => Iff.rfl
  | D :: Ds, h, x :: m => by
    rw [Across, Across, h D (.head _), across_agree Ds (fun D hD => h D (.tail _ hD)) m]

/-- A family gets the same arguments in every row if they are an object. -/
theorem results_asked {xs ys : Items} {F : Family} {read} {f} (h : results read ys = some f)
    (hs : source library xs = some (F, ys)) {fs : Fields} (plain : asked xs = some fs) (a b : Env) :
    f a = f b := by
  have same (r : Env) : fills r ys = some ys := by
    have := asked_fills plain r
    unfold source at hs
    split at hs
    · obtain ⟨G, -, e⟩ := Option.map_eq_some_iff.mp hs
      cases e
      rw [fills, show fill r (.word _) = some (.word _) from rfl, Option.bind_some] at this
      obtain ⟨zs, hz, e⟩ := Option.map_eq_some_iff.mp this
      cases e
      exact hz
    · contradiction
  unfold results at h
  split at h
  · obtain ⟨vs, -, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  · cases h; simp only [same]

mutual
theorem term_agree : (d : Data) → {f : Fun} → term library d = some f → {a b : Env} →
    Agree (mentions d) a b → f a = f b
  | .int _, _, h, _, _, _ => by rw [term] at h; cases h; rfl
  | .bool _, _, h, _, _, _ => by rw [term] at h; cases h; rfl
  | .word _, _, h, _, _, _ => by rw [term] at h; cases h; rfl
  | .object _, _, h, _, _, _ => by rw [term] at h; contradiction
  | .list .nil, _, h, _, _, _ => by rw [term] at h; contradiction
  | .list (.cons (.word w) xs), _, h, _, _, e => by
    rw [term] at h
    split at h
    · next hw => subst hw; exact unknown_agree h e
    · next hw => exact operation_agree w xs h (mentions_operation hw xs ▸ e)
  | .list (.cons (.int _) _), _, h, _, _, _ => by simp [term] at h
  | .list (.cons (.bool _) _), _, h, _, _, _ => by simp [term] at h
  | .list (.cons (.list _) _), _, h, _, _, _ => by simp [term] at h
  | .list (.cons (.object _) _), _, h, _, _, _ => by simp [term] at h

theorem operation_agree (w : Nat) : (xs : Items) → {f : Fun} → operation library w xs = some f →
    {a b : Env} → Agree (mentionedBy w xs) a b → f a = f b
  | .nil, _, h, _, _, _ => by
    rw [operation] at h
    split at h
    · cases h; rfl
    · contradiction
  | .cons (.object ds) xs, f, h, a, b, e => by
    rw [operation.eq_def] at h
    dsimp only at h
    split at h
    · next hw =>
      split at h
      · cases h
        subst hw
        exact reply_agree e
      · contradiction
    · next hw =>
      obtain ⟨row, hr, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨fs, hf, h⟩ := Option.bind_eq_some_iff.mp h
      rw [mentionedBy_inner hw, mentioned, mentions] at e
      exact ask_agree h (fun x => congrFun (frame_agree ds hr (e.left.append x)) x)
        fun g hg x => terms_agree xs hf (e.right.append x) g hg
  | .cons (.word v) xs, _, h, _, _, e => plain_agree (.word v) h nofun
    (mentionedBy_plain (x := .word v) nofun ▸ e)
    (fun h => term_agree _ h) (fun h => terms_agree xs h) nofun
  | .cons (.int v) xs, _, h, _, _, e => plain_agree (.int v) h nofun
    (mentionedBy_plain (x := .int v) nofun ▸ e)
    (fun h => term_agree _ h) (fun h => terms_agree xs h) nofun
  | .cons (.bool v) xs, _, h, _, _, e => plain_agree (.bool v) h nofun
    (mentionedBy_plain (x := .bool v) nofun ▸ e)
    (fun h => term_agree _ h) (fun h => terms_agree xs h) nofun
  | .cons (.list es) xs, _, h, _, _, e => plain_agree (.list es) h nofun
    (mentionedBy_plain (x := .list es) nofun ▸ e)
    (fun h => term_agree _ h) (fun h => terms_agree xs h)
    fun _ he _ hf => by cases he; exact terms_agree es hf

theorem terms_agree : (xs : Items) → {fs : List Fun} → terms library xs = some fs → {a b : Env} →
    Agree (mentioned xs) a b → ∀ f ∈ fs, f a = f b
  | .nil, _, h, _, _, _, _, m => by rw [terms] at h; cases h; nomatch m
  | .cons x xs, _, h, _, _, e, g, m => by
    rw [terms] at h
    obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fs, hfs, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [mentioned] at e
    rcases List.mem_cons.mp m with rfl | m
    · exact term_agree x hf e.left
    · exact terms_agree xs hfs e.right g m

theorem domain_agree : (d : Data) → {D : Env → Value → Prop} → domain library d = some D →
    {a b : Env} → Agree (mentions d) a b → D a = D b
  | .word w, D, h, a, b, _ => by
    rw [domain] at h
    split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · contradiction
  | .list xs, D, h, a, b, e => by
    rw [domain] at h
    obtain ⟨fs, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    have same := terms_agree xs hf (e.entries (asked_terms hf))
    funext v
    refine propext ⟨?_, ?_⟩ <;> rintro ⟨f, m, h⟩
    · exact ⟨f, m, same f m ▸ h⟩
    · exact ⟨f, m, (same f m).symm ▸ h⟩
  | .object (.cons n (.list xs) .nil), D, h, a, b, e => by
    rw [domain] at h
    rw [mentions, mentionedIn, mentionedIn] at e
    split at h
    · obtain ⟨fs, hf, h⟩ := Option.bind_eq_some_iff.mp h
      have same := terms_agree xs hf (e.left.entries (asked_terms hf))
      split at h
      · cases h
        simp only [same _ (.head _), same _ (.tail _ (.head _))]
      · contradiction
    · split at h
      · obtain ⟨⟨F, ys⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨vs, hv, rfl⟩ := Option.map_eq_some_iff.mp h
        cases plain : asked xs with
        | none => simp only [results_agree hv (source_mentions hs ▸ e.left.entries plain)]
        | some fs => simp only [results_asked hv hs plain a b]
      · split at h
        · obtain ⟨Ds, hD, rfl⟩ := Option.map_eq_some_iff.mp h
          simp only [across_agree Ds (axes_agree xs hD (e.left.entries (asked_axes hD)))]
        · split at h
          · obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp h
            simp only [term_agree (.list xs) hf e.left]
          · contradiction
  | .int _, _, h, _, _, _ => by simp [domain] at h
  | .bool _, _, h, _, _, _ => by simp [domain] at h
  | .object .nil, _, h, _, _, _ => by simp [domain] at h
  | .object (.cons _ (.word _) _), _, h, _, _, _ => by simp [domain] at h
  | .object (.cons _ (.int _) _), _, h, _, _, _ => by simp [domain] at h
  | .object (.cons _ (.bool _) _), _, h, _, _, _ => by simp [domain] at h
  | .object (.cons _ (.object _) _), _, h, _, _, _ => by simp [domain] at h
  | .object (.cons _ (.list _) (.cons _ _ _)), _, h, _, _, _ => by simp [domain] at h

theorem axes_agree : (ds : Items) → {Ds : List (Env → Value → Prop)} → axes library ds = some Ds →
    {a b : Env} → Agree (mentioned ds) a b → ∀ D ∈ Ds, D a = D b
  | .nil, _, h, _, _, _, _, m => by rw [axes] at h; cases h; nomatch m
  | .cons d ds, _, h, _, _, e, D, m => by
    rw [axes] at h
    obtain ⟨C, hC, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Ds, hD, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [mentioned] at e
    rcases List.mem_cons.mp m with rfl | m
    · exact domain_agree d hC e.left
    · exact axes_agree ds hD e.right D m

theorem frame_agree : (ds : Fields) → {row : Env → Env → Prop} → frame library ds = some row →
    {a b : Env} → Agree (mentionedIn ds) a b → row a = row b
  | .nil, _, h, _, _, _ => by rw [frame] at h; cases h; rfl
  | .cons n d ds, _, h, _, _, e => by
    rw [frame] at h
    obtain ⟨D, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨row, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [mentionedIn] at e
    simp only [domain_agree d hd e.left, frame_agree ds hr e.right]
end

end Problema.General
