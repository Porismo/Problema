import Problema.Library
import Problema.Phrase
/-!
The whole language. A question that names its unknowns has its general meaning. Every other
question means what the dictionary says. `Posed` says that Lean's own readers find the same
question in both texts of a certificate, and that this question has the given meaning in the
whole language. The calculation only needs the few families that a question uses.
-/

namespace Problema.General

/-! ### More families change nothing -/

/-- Every family of `small` stands under its word in `large`. -/
def Within (small large : List Family) : Prop :=
  ∀ w F, family small w = some F → family large w = some F

section
variable {small large : List Family}

theorem source_within (within : Within small large) {xs : Items} {F : Family × Items}
    (h : source small xs = some F) :
    source large xs = some F := by
  unfold source at h ⊢
  split at h
  · obtain ⟨G, hG, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [within _ _ hG]; rfl
  · contradiction

/-- The operations whose first argument does not declare names. -/
theorem plain_within (within : Within small large) {w : Nat} (x : Data) (xs : Items) {f : Fun}
    (h : operation small w (.cons x xs) = some f) (hx : ∀ ds, x ≠ .object ds)
    (one : ∀ {f}, term small x = some f → term large x = some f)
    (many : ∀ {fs}, terms small xs = some fs → terms large xs = some fs)
    (row : ∀ es, x = .list es → ∀ {fs}, terms small es = some fs → terms large es = some fs) :
    operation large w (.cons x xs) = some f := by
  rw [operation.eq_def] at h ⊢
  split at h
  · contradiction
  · next ds _ he => cases he; exact absurd rfl (hx ds)
  · next y ys _ he =>
    cases he
    split at h
    · next hw =>
      rw [ite_eq_left hw]
      split at h
      · obtain ⟨fs, hf, h⟩ := Option.bind_eq_some_iff.mp h
        rw [row _ rfl hf]; exact h
      · contradiction
    · next hw =>
      rw [ite_eq_right hw]
      split at h
      · next op ho =>
        obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨fs, hf, h⟩ := Option.bind_eq_some_iff.mp h
        rw [one hg, Option.bind_some, many hf]; exact h
      · obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨fs, hf, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [one hg, Option.bind_some, many hf]; rfl
      · obtain ⟨F, hF, h⟩ := Option.bind_eq_some_iff.mp h
        rw [within _ _ hF]; exact h

mutual
theorem term_within (within : Within small large) : (d : Data) → {f : Fun} →
    term small d = some f → term large d = some f
  | .int _, _, h => by rw [term] at h ⊢; exact h
  | .bool _, _, h => by rw [term] at h ⊢; exact h
  | .word _, _, h => by rw [term] at h ⊢; exact h
  | .object _, _, h => by rw [term] at h; contradiction
  | .list .nil, _, h => by rw [term] at h; contradiction
  | .list (.cons (.word w) xs), _, h => by
    rw [term] at h ⊢
    split at h
    · next hw => rw [ite_eq_left hw]; exact h
    · next hw => rw [ite_eq_right hw]; exact operation_within within w xs h
  | .list (.cons (.int _) _), _, h => by simp [term] at h
  | .list (.cons (.bool _) _), _, h => by simp [term] at h
  | .list (.cons (.list _) _), _, h => by simp [term] at h
  | .list (.cons (.object _) _), _, h => by simp [term] at h

theorem operation_within (within : Within small large) (w : Nat) : (xs : Items) → {f : Fun} →
    operation small w xs = some f →
    operation large w xs = some f
  | .nil, _, h => by rw [operation] at h ⊢; exact h
  | .cons (.object ds) xs, _, h => by
    rw [operation.eq_def] at h ⊢
    dsimp only at h ⊢
    split at h
    · next hw => rw [ite_eq_left hw]; exact h
    · next hw =>
      rw [ite_eq_right hw]
      obtain ⟨row, hr, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨fs, hf, h⟩ := Option.bind_eq_some_iff.mp h
      rw [frame_within within ds hr, Option.bind_some, terms_within within xs hf]; exact h
  | .cons (.word a) xs, _, h => plain_within within (.word a) xs h nofun (term_within within _)
      (terms_within within xs) nofun
  | .cons (.int a) xs, _, h => plain_within within (.int a) xs h nofun (term_within within _)
      (terms_within within xs) nofun
  | .cons (.bool a) xs, _, h => plain_within within (.bool a) xs h nofun (term_within within _)
      (terms_within within xs) nofun
  | .cons (.list es) xs, _, h => plain_within within (.list es) xs h nofun (term_within within _)
      (terms_within within xs)
    fun _ he => by cases he; exact terms_within within es

theorem terms_within (within : Within small large) : (xs : Items) → {fs : List Fun} →
    terms small xs = some fs →
    terms large xs = some fs
  | .nil, _, h => by rw [terms] at h ⊢; exact h
  | .cons x xs, _, h => by
    rw [terms] at h ⊢
    obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fs, hfs, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [term_within within x hf, terms_within within xs hfs]; rfl

theorem domain_within (within : Within small large) : (d : Data) → {D : Env → Value → Prop} →
    domain small d = some D →
    domain large d = some D
  | .word _, _, h => by rw [domain] at h ⊢; exact h
  | .list xs, _, h => by
    rw [domain] at h ⊢
    obtain ⟨fs, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [terms_within within xs hf]; rfl
  | .object (.cons n (.list xs) .nil), _, h => by
    rw [domain] at h ⊢
    split at h
    · next hn =>
      rw [ite_eq_left hn]
      obtain ⟨fs, hf, h⟩ := Option.bind_eq_some_iff.mp h
      rw [terms_within within xs hf]; exact h
    · next hn =>
      rw [ite_eq_right hn]
      split at h
      · next hm =>
        rw [ite_eq_left hm]
        obtain ⟨F, hF, h⟩ := Option.bind_eq_some_iff.mp h
        rw [source_within within hF]; exact h
      · next hm =>
        rw [ite_eq_right hm]
        split at h
        · next hs =>
          rw [ite_eq_left hs]
          obtain ⟨Ds, hD, rfl⟩ := Option.map_eq_some_iff.mp h
          rw [axes_within within xs hD]; rfl
        · next hs =>
          rw [ite_eq_right hs]
          split at h
          · next hi =>
            rw [ite_eq_left hi]
            obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp h
            rw [term_within within (.list xs) hf]; rfl
          · contradiction
  | .int _, _, h => by simp [domain] at h
  | .bool _, _, h => by simp [domain] at h
  | .object .nil, _, h => by simp [domain] at h
  | .object (.cons _ (.word _) _), _, h => by simp [domain] at h
  | .object (.cons _ (.int _) _), _, h => by simp [domain] at h
  | .object (.cons _ (.bool _) _), _, h => by simp [domain] at h
  | .object (.cons _ (.object _) _), _, h => by simp [domain] at h
  | .object (.cons _ (.list _) (.cons _ _ _)), _, h => by simp [domain] at h

theorem axes_within (within : Within small large) : (ds : Items) →
    {Ds : List (Env → Value → Prop)} → axes small ds = some Ds → axes large ds = some Ds
  | .nil, _, h => by rw [axes] at h ⊢; exact h
  | .cons d ds, _, h => by
    rw [axes] at h ⊢
    obtain ⟨D, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Ds, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [domain_within within d hd, Option.bind_some, axes_within within ds hs]; rfl

theorem frame_within (within : Within small large) : (ds : Fields) → {row : Env → Env → Prop} →
    frame small ds = some row →
    frame large ds = some row
  | .nil, _, h => by rw [frame] at h ⊢; exact h
  | .cons n d ds, _, h => by
    rw [frame] at h ⊢
    obtain ⟨D, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨row, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [domain_within within d hd, Option.bind_some, frame_within within ds hr]; rfl
end

theorem cost_within (within : Within small large) {d : Data} {c : Env → Option (List Rat)}
    (h : cost small d = some c) :
    cost large d = some c := by
  unfold cost at h ⊢
  split at h
  · next xs =>
    obtain ⟨fs, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    dsimp only
    rw [terms_within within xs hf]; rfl
  · obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    dsimp only
    rw [term_within within _ hf]; rfl

theorem request_within (within : Within small large) {scope rule : Env → Prop} : (a : Request) →
    {m : Meaning Env (Reply a)} →
    request small scope rule a = some m → request large scope rule a = some m
  | .one, _, h | .unique, _, h | .all, _, h | .count, _, h | .classify, _, h => h
  | .min c, _, h | .max c, _, h => by
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [request, cost_within within hf]; rfl
  | .prove c, _, h => by
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [request, term_within within c hf]; rfl

theorem readable_within (within : Within small large) {c : Data} (h : Readable small c) :
    Readable large c := by
  unfold Readable at h ⊢
  split at h
  · split at h
    · exact h
    · exact h.imp id fun ⟨f, r, hf, h⟩ => ⟨f, r, within _ _ hf, h⟩
  · exact h

/-- What a question means in a small library, it means in a larger one. -/
theorem meaning_within (within : Within small large) {q : Statement}
    {m : Meaning Env (Reply q.request)}
    (h : meaning small q = some m) : meaning large q = some m := by
  unfold meaning at h ⊢
  split at h
  · next ds hs =>
    split at h
    · next ok =>
      rw [ite_eq_left ⟨ok.1, fun c hc => readable_within within (ok.2 c hc)⟩]
      obtain ⟨row, hr, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
      rw [frame_within within ds hr, Option.bind_some, term_within within _ hf, Option.bind_some]
      exact request_within within _ h
    · contradiction
  · contradiction

end

theorem Library.distinct : (Library.all.map Family.word).Nodup := by decide +kernel

/-- Families from the library stand in it under their words. -/
theorem Library.within {small : List Family} (h : ∀ F ∈ small, F ∈ Library.all) :
    Within small Library.all := by
  have key : ∀ (fs : List Family) (w : Nat) (F : Family), (fs.map Family.word).Nodup → F ∈ fs →
      F.word = w → fs.find? (fun f => f.word == w) = some F := by
    intro fs w F nd m e
    induction fs with
    | nil => nomatch m
    | cons G fs ih =>
      have nd := List.nodup_cons.mp nd
      rw [List.find?_cons]
      by_cases eq : G.word = w
      · simp only [eq, BEq.rfl]
        rcases List.mem_cons.mp m with rfl | m
        · rfl
        · exact absurd (eq ▸ e ▸ List.mem_map_of_mem m) nd.1
      · rw [show (G.word == w) = false from by simpa using eq]
        rcases List.mem_cons.mp m with rfl | m
        · exact absurd e eq
        · exact ih nd.2 m
  intro w F hF
  have m := List.mem_of_find?_eq_some hF
  have e := List.find?_some hF
  exact key _ _ _ Library.distinct (h F m) (by simpa using e)

/-! ### The whole language -/

/-- Questions that name their unknowns, in the general language. -/
noncomputable def topic (library : List Family) : Topic where
  word := w!"domains"
  read q := (meaning library q).map fun m => ⟨Env, Reply q.request, m⟩

/-- What a question means: its general meaning, or else what the dictionary says. -/
noncomputable def whole (q : Statement) : Option Reference :=
  match (topic Library.all).meaning q with
  | some m => some m
  | none => @Problema.meaning ⟨[]⟩ q

/-- Letters and signs that everyone can tell apart, and line breaks. -/
def legible (cs : List Nat) : Bool := cs.all fun c => Nat.beq c 10 || (Nat.ble 32 c && Nat.ble c 126)

/-- The question of an English text, in one of the two forms. The dictionary has to understand a
question in its own form, and the general language one in the other form. -/
noncomputable def english (text : String) : Option Statement :=
  if legible (codes text) then
    match Wording.read text with
    | some q => if (@Problema.meaning ⟨[]⟩ q).isSome then some q else none
    | none => (Phrase.read text).filter fun q => ((topic Library.all).meaning q).isSome
  else none

/-- Two texts that differ before one of them ends. -/
def clash : List Nat → List Nat → Bool
  | a :: as, b :: bs => if a = b then clash as bs else true
  | _, _ => false

theorem clash_append : {a b c d : List Nat} → clash a b = true → a ++ c ≠ b ++ d
  | a :: as, b :: bs, _, _, h => by
    unfold clash at h
    split at h
    · intro e; exact clash_append h (List.cons.inj e).2
    · next ne => intro e; exact ne (List.cons.inj e).1
  | [], _, _, _, h => by simp [clash] at h
  | _ :: _, [], _, _, h => by simp [clash] at h

/-- No statement of the dictionary begins like the text of a general question. -/
theorem separate (q : Statement) (r : List Nat) : Wording.write q ≠ Phrase.first ++ r := by
  have known : ∀ e ∈ Wording.openings, clash (Word.bytes e.2 ++ [10]) Phrase.first = true := by
    decide +kernel
  have opening : clash (Word.bytes (Wording.opening q.rule) ++ [10]) Phrase.first = true := by
    unfold Wording.opening Wording.line
    cases Wording.listed q.rule
    · rw [Bool.cond_false]
      cases e : Wording.openings.lookup (Wording.head q.rule) with
      | none => decide +kernel
      | some o => exact known _ (of_lookup e)
    · rw [Bool.cond_true]; decide +kernel
  unfold Wording.write
  cases q.scope <;> simp only [Wording.lines, List.append_assoc]
  case result => rw [← List.append_assoc]; exact clash_append opening
  all_goals exact clash_append (by decide +kernel)

/-- A text has one of the two forms at most. -/
theorem apart {text : String} {q : Statement} (h : Phrase.read text = some q) :
    Wording.read text = none := by
  have ⟨r, general⟩ : ∃ r, codes text = Phrase.first ++ r := by
    unfold Phrase.read at h
    split at h
    · next p hp =>
      split at h
      · next e =>
        rw [← e]
        unfold Phrase.write at e ⊢
        split at e
        · exact ⟨_, rfl⟩
        · rw [← e, show Phrase.parse [] = none from rfl] at hp; contradiction
      · contradiction
    · contradiction
  unfold Wording.read
  split
  · next p _ =>
    split
    · next e => exact absurd (e.trans general) (separate p r)
    · rfl
  · rfl

/-! ### Certificates -/

/-- Both texts ask the same question, and `reference` is what it means. -/
def Posed {X A : Type} (json text : String) (reference : Meaning X A) : Prop :=
  ∃ q, Json.question json = some q ∧ english text = some q ∧ whole q = some ⟨X, A, reference⟩

namespace Posed
variable {X A : Type} {json text : String} {reference : Meaning X A}

/-- What the question of the JSON text means. -/
theorem json_meaning (h : Posed json text reference) :
    (Json.question json).bind whole = some ⟨X, A, reference⟩ := by
  obtain ⟨q, hj, -, hm⟩ := h
  rw [hj]; exact hm

/-- What the question of the English text means. -/
theorem english_meaning (h : Posed json text reference) :
    (english text).bind whole = some ⟨X, A, reference⟩ := by
  obtain ⟨q, -, he, hm⟩ := h
  rw [he]; exact hm

end Posed

/-- The families at these places of the library. -/
noncomputable def Library.pick (places : List Nat) : List Family :=
  places.filterMap fun i => Library.all[i]?

theorem Library.pick_all (places : List Nat) : ∀ F ∈ Library.pick places, F ∈ Library.all := by
  intro F h
  obtain ⟨i, -, h⟩ := List.mem_filterMap.mp h
  exact mem_at h

/-- What a question means for some families of the library, it means for all of them. -/
theorem topic_eq {library : List Family} (listed : ∀ F ∈ library, F ∈ Library.all) {q : Statement}
    {m : Meaning Env (Reply q.request)} (h : meaning library q = some m) :
    (topic Library.all).meaning q = some ⟨Env, Reply q.request, m⟩ := by
  have large := meaning_within (Library.within listed) h
  have word : q.topic = (topic Library.all).word := by
    unfold meaning at h
    unfold Statement.topic
    split at h
    · next hs => rw [hs]; rfl
    · contradiction
  unfold Topic.meaning
  rw [ite_eq_left word]
  simp only [topic, large]
  rfl

/-! ### What a check gives -/

/-- Whether the calculation understands a question. It searches nothing to find out. -/
noncomputable def known (library : Tools) (samples : List Env) (q : Statement) : Bool :=
  (check library samples q none none []).isSome

section
variable {library : Tools} {samples : List Env} {q : Statement}

theorem known_means (h : known library samples q = true) : (meaning (families library) q).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨m, hm, -⟩ := check_correct hv
  rw [hm]; rfl

/-- What a known question means. -/
noncomputable def sense (h : known library samples q = true) : Meaning Env (Reply q.request) :=
  (meaning (families library) q).get (known_means h)

theorem sense_eq (k : known library samples q = true) : meaning (families library) q = some (sense k) :=
  (Option.some_get _).symm

-- To compare two statements about a question, Lean does not have to calculate what it means. That
-- would take twice as long with each further name.
attribute [irreducible] sense

variable {k : known library samples q = true} {w : Option Env} {hints : List Env}

/-- One part of what a check has settled. -/
theorem part {a : Option (Answer q.request)} {v : Verdict}
    (h : check library samples q w a hints = some v)
    (f : Verdict → Option Bool) : (check library samples q w a hints).bind f = f v := by
  rw [h]; rfl

theorem settled {a : Option (Answer q.request)} {f : Verdict → Option Bool} {b : Bool}
    (h : (check library samples q w a hints).bind f = some b) : ∃ v, f v = some b ∧
      Tells v.covered (Coverage (sense k).feasible w) ∧ Tells v.coherent
        (sense k).problem.coherent ∧
      ∀ x, a = some x → Tells v.valid ((sense k).problem.valid x.means) := by
  obtain ⟨v, hv, hb⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m, hm, claims⟩ := check_correct hv
  cases (sense_eq k).symm.trans hm
  exact ⟨v, hb, claims⟩

theorem covered (a : Option (Answer q.request))
    (h : (check library samples q w a hints).bind Verdict.covered = some true) :
    Coverage (sense k).feasible w := by
  obtain ⟨v, hv, claims⟩ := settled (k := k) h
  exact (claims.1 _ hv).mpr rfl

theorem coherent (a : Option (Answer q.request))
    (h : (check library samples q w a hints).bind Verdict.coherent = some true) :
    (sense k).problem.coherent := by
  obtain ⟨v, hv, claims⟩ := settled (k := k) h
  exact (claims.2.1 _ hv).mpr rfl

theorem refuted (a : Option (Answer q.request))
    (h : (check library samples q w a hints).bind Verdict.coherent = some false) :
    ¬ (sense k).problem.coherent := by
  obtain ⟨v, hv, claims⟩ := settled (k := k) h
  exact fun c => nomatch (claims.2.1 _ hv).mp c

theorem correct {a : Answer q.request}
    (h : (check library samples q w (some a) hints).bind Verdict.valid = some true) :
    (sense k).problem.valid a.means := by
  obtain ⟨v, hv, claims⟩ := settled (k := k) h
  exact (claims.2.2 _ rfl _ hv).mpr rfl

theorem incorrect {a : Answer q.request}
    (h : (check library samples q w (some a) hints).bind Verdict.valid = some false) :
    ¬ (sense k).problem.valid a.means := by
  obtain ⟨v, hv, claims⟩ := settled (k := k) h
  exact fun c => nomatch (claims.2.2 _ rfl _ hv).mp c

/-- The JSON text is what the writer prints for the data, so the reader finds it. The names and
labels of a question are short and ASCII. -/
theorem Posed.intro {json text : String} (k : known library samples q = true) {places : List Nat}
    (listed : families library = Library.pick places)
    (data : Data) (json_text : json = String.ofList (Print.json false data []))
    (json_plain : Print.ascii data = true) (json_question : Statement.ofJson data = some q)
    (text_legible : legible (codes text) = true) (text_question : Phrase.read text = some q) :
    Posed json text (sense k) := by
  have means := topic_eq (listed ▸ Library.pick_all places) (sense_eq k)
  refine ⟨q, ?_, ?_, by rw [whole, means]⟩
  · rw [Json.question, Print.read_json json_text json_plain]; exact json_question
  · rw [english, ite_eq_left text_legible, apart text_question, text_question]
    simp only [Option.filter, means, Option.isSome_some, ite_eq_left]

end

/-! ### The text of an answer -/

/-- A single value in an answer. A fraction is in lowest terms, so each value has one form. -/
def Atom.ofJson : Data → Option Atom
  | .int i => some (.int i)
  | .bool b => some (.bit b)
  | .word w => some (.word w)
  | .list (.cons (.word w) (.cons (.int n) (.cons (.int (.ofNat d)) .nil))) =>
    if w = w!"div" && Nat.blt 1 d && Nat.beq (n.natAbs.gcd d) 1 then some (.ratio (mkRat n d)) else none
  | _ => none

/-- Several single values. -/
def Tuple.ofJson : Items → Option Tuple
  | .nil => some []
  | .cons d ds => (Atom.ofJson d).bind fun a => (ofJson ds).map fun m => a :: m

/-- The members of a set in an answer. A tuple has two parts or more. -/
def membersIn : Items → Option (List Tuple)
  | .nil => some []
  | .cons d ds =>
    let member : Option Tuple := match d with
      | e!["tuple" | xs] => (Tuple.ofJson xs).filter fun m : Tuple => Nat.blt 1 m.length
      | d => (Atom.ofJson d).map fun a => [a]
    member.bind fun m => (membersIn ds).map fun ms => m :: ms

/-- A value in an answer. The members of a set stand in increasing order, each of them once. -/
noncomputable def Value.ofJson : Data → Option Value
  | e!["set" | ds] =>
    (membersIn ds).bind fun ms => if Members.sorted ms then some (.set ms) else none
  | d => (Atom.ofJson d).map Atom.value

/-- A solution: the names with their values. -/
noncomputable def solution : Fields → Option Env
  | .nil => some []
  | .cons n d fs => (Value.ofJson d).bind fun v => (solution fs).map fun r => (n, v) :: r

noncomputable def solutionsIn : Items → Option (List Env)
  | .nil => some []
  | .cons (.object fs) xs => (solution fs).bind fun r => (solutionsIn xs).map fun rs => r :: rs
  | _ => none

/-- Read an answer to a question with this request. -/
noncomputable def Answer.ofJson : (a : Request) → Data → Option (Answer a)
  | .one, .object fs | .unique, .object fs | .min _, .object fs | .max _, .object fs => solution fs
  | .all, .list xs => solutionsIn xs
  | .count, .int (.ofNat n) => some (some n)
  | .classify, .word w =>
    [Ask.Shape.empty, .singleton, .boundedMany, .unbounded].find? fun s => Nat.beq (label s) w
  | .prove _, .bool true => some ()
  | _, _ => none

/-- The JSON text of an answer says `a`. -/
def Answered (text : String) {r : Request} (a : Answer r) : Prop :=
  (Json.read text).bind (Answer.ofJson r) = some a

theorem Answered.intro {text : String} {r : Request} {a : Answer r} (data : Data)
    (written : text = String.ofList (Print.json false data [])) (plain : Print.ascii data = true)
    (read : Answer.ofJson r data = some a) : Answered text a := by
  rw [Answered, Print.read_json written plain]; exact read

/-! ### One row -/

/-- What can be seen at one row: whether its values are in the domains, whether the rule is
true, its cost and whether the claim is true. If a cost is asked for, a rule only counts as
true where the cost is defined. -/
structure Sight where
  scope : Bool
  rule : Bool
  cost : Option (List Rat)
  claim : Bool
  deriving DecidableEq

/-- What a request adds to the view of a row. There is no view if something in it is not settled. -/
noncomputable def view (library : Tools) (scope rule : Bool) (x : Env) :
    Request → Option Sight
  | .min c | .max c => (price library c).bind fun c => (c.cost.at x).map fun c =>
    ⟨scope, rule && c.isSome, c, false⟩
  | .prove c => (run library c).bind fun c => (c.value.at x).map fun c =>
    ⟨scope, rule, none, yes c⟩
  | _ => some ⟨scope, rule, none, false⟩

noncomputable def sight (library : Tools) (q : Statement) (x : Env) : Option Sight :=
  match q.scope with
  | .named ds => (fits library ds).bind fun row => (run library q.rule).bind fun f =>
    (row x x).bind fun scope => (f.value.at x).bind fun rule =>
      view library scope (yes rule) x q.request
  | _ => none

/-- A view shows what the meaning says about the row. -/
def Sight.Shows {A : Type} (s : Sight) (m : Meaning Env A) (x : Env) : Prop :=
  (m.inScope x ↔ s.scope = true) ∧ (m.rule x ↔ s.rule = true) ∧
    (∀ c, s.cost = some c → m.question.costs x c) ∧ (m.question.asserts x ↔ s.claim = true)

theorem Sight.Shows.feasible {A : Type} {s : Sight} {m : Meaning Env A} {x : Env} (h : s.Shows m x)
    (scope : s.scope = true) (rule : s.rule = true) : m.feasible x := by
  have a := h.1.mpr scope
  have b := h.2.1.mpr rule
  unfold Meaning.inScope at a
  unfold Meaning.feasible
  split at a
  · next e => rw [e]; exact b
  · next e => rw [e]; exact ⟨a, b⟩

theorem view_correct {library : Tools} {row : Env → Prop} {scope : Bool} {rule : Fun}
    {x : Env} (e : row x ↔ scope = true) : (a : Request) → {m : Meaning Env (Reply a)} →
      {s : Sight} →
    request (families library) row (fun x => rule x = some (.bit true)) a = some m →
    view library scope (yes (rule x)) x a = some s → s.Shows m x
  | .one, _, _, h, k | .unique, _, _, h, k | .all, _, _, h, k | .count, _, _, h, k
  | .classify, _, _, h, k => by
    cases h; cases k
    exact ⟨e, yes_iff.symm, nofun, by simp [Question.asserts]⟩
  | .min c, _, _, h, k | .max c, _, _, h, k => by
    obtain ⟨p, hp, k⟩ := Option.bind_eq_some_iff.mp k
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp k
    obtain ⟨c, hc, right⟩ := price_correct hp
    rw [request, hc] at h
    cases h
    cases right.cost.at hv
    refine ⟨e, by simp only [Bool.and_eq_true, yes_iff], ?_, by simp [Question.asserts]⟩
    intro v hv
    exact heq_of_eq (congrArg (Option.getD · []) hv)
  | .prove c, _, _, h, k => by
    obtain ⟨l, hl, k⟩ := Option.bind_eq_some_iff.mp k
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp k
    obtain ⟨c, hc, right⟩ := run_correct _ hl
    rw [request, hc] at h
    cases h
    cases right.at hv
    exact ⟨e, yes_iff.symm, nofun, yes_iff.symm⟩

theorem sight_correct {library : Tools} {samples : List Env} {q : Statement}
    (k : known library samples q = true)
    {x : Env} {s : Sight} (h : sight library q x = some s) : s.Shows (sense k) x := by
  have e := sense_eq k
  generalize sense k = m at e
  unfold sight at h
  unfold meaning at e
  split at h
  · next ds hs =>
    simp only [hs] at e
    obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨scope, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rule, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨D, hD, same⟩ := fits_correct ds hrow
    obtain ⟨f, hf, right⟩ := run_correct _ hl
    cases right.at hr
    split at e
    · rw [hD, Option.bind_some, hf, Option.bind_some] at e
      exact view_correct (row := fun x => D x x) (same x x _ hx) _ e h
    · contradiction
  · contradiction

open Lean Meta Elab Tactic Term

/-- `question% "json"` is the question that a JSON text asks. -/
elab "question% " text:str : term => do
  let some q := Json.question text.getString | throwError "the text asks no question"
  return q.expr

/-- The words of the families that a closed list or library names. -/
private partial def words (library : Lean.Expr) : MetaM (List String) := do
  match library with
  | .letE _ _ value body _ => words (body.instantiate1 value)
  | .const name _ =>
    let some value := (← getConstInfo name).value? | throwError "expected a list of families"
    words value
  | _ => match library.getAppFnArgs with
    | (``Tools.mk, #[solvers, _, _]) => words solvers
    | (``List.nil, _) => return []
    | (``List.cons, #[_, .const (.str _ word) _, rest]) => return word :: (← words rest)
    | _ => throwError "expected a list of families"

/-- `posed sensible` proves `Posed "json" "english" reference` for the question that the theorem
`sensible : known library samples question = true` is about. The kernel does the work. -/
elab "posed " sensible:ident : tactic => liftMetaTactic fun goal => goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let (``Posed, #[_, _, json, text, _]) := target.getAppFnArgs
    | throwError "expected a goal of the form Posed json english reference"
  let .lit (.strVal j) := json | throwError "expected the JSON text"
  let some data := Json.read j | throwError "the JSON text is not in its canonical form"
  let known ← mkConstWithFreshMVarLevels (← resolveGlobalConstNoOverload sensible)
  let (``Eq, #[_, left, _]) := (← inferType known).getAppFnArgs
    | throwError "expected a theorem known library samples question = true"
  let (``General.known, #[library, samples, q]) := left.getAppFnArgs
    | throwError "expected a theorem known library samples question = true"
  let all ← words (mkConst ``Library.all)
  let places ← (← words library).mapM fun x => match all.idxOf? x with
    | some i => pure i
    | none => throwError "{x} is no family of the library"
  let same (level : Nat) (type value : Lean.Expr) :=
    mkApp2 (mkConst ``Eq.refl [.ofNat level]) type value
  let some' (level : Nat) (type value : Lean.Expr) :=
    same level (mkApp (mkConst ``Option [.ofNat (level - 1)]) type)
      (mkApp2 (mkConst ``Option.some [.ofNat (level - 1)]) type value)
  let found := some' 1 (mkConst ``Statement) q
  let yes := same 1 (mkConst ``Bool) (toExpr true)
  goal.assign <| mkAppN (mkConst ``Posed.intro) #[library, samples, q, json, text, known,
    toExpr places,
    same 1 (mkApp (mkConst ``List [0]) (mkConst ``Family)) (mkApp (mkConst ``families) library),
    data.expr, same 1 (mkConst ``String) json, yes, found, yes, found]
  return []

/-- Prove `Answered "json" answer`. The kernel does the work. -/
elab "answered" : tactic => liftMetaTactic fun goal => goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let (``Answered, #[text, request, answer]) := target.getAppFnArgs
    | throwError "expected a goal of the form Answered json answer"
  let .lit (.strVal s) := text | throwError "expected the JSON text"
  let some data := Json.read s | throwError "the JSON text is not in its canonical form"
  let same (type value : Lean.Expr) := mkApp2 (mkConst ``Eq.refl [1]) type value
  goal.assign <| mkAppN (mkConst ``Answered.intro) #[text, request, answer, data.expr,
    same (mkConst ``String) text, same (mkConst ``Bool) (toExpr true),
    same (mkApp (mkConst ``Option [0]) (mkApp (mkConst ``Answer) request))
      (mkApp2 (mkConst ``Option.some [0]) (mkApp (mkConst ``Answer) request) answer)]
  return []

end Problema.General
