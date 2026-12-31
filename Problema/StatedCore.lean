import Problema.MeaningCore
import Problema.Print
import Lean.Elab.Tactic.Basic
/-!
Core `Stated` proposition and `stated` tactic without pulling the full domain-pack
dictionary (`Problema.Meaning`). Certificates for core topics import this slim module
instead of all domain packs.
-/

namespace Problema

/-- Questions have no parameters, unless a family of questions gives them values. -/
instance (priority := low) : Parameters := ⟨[]⟩

/-- What a JSON text asks. -/
def Json.question (text : String) : Option Statement :=
  (Json.read text).bind Statement.ofJson

variable {X A : Type} {topic : Topic} {json english : String} {reference : Meaning X A}

/-- Both texts ask the same question, and `reference` is what it means. -/
def Stated (topic : Topic) (json english : String) (reference : Meaning X A) : Prop :=
  ∃ question : Statement,
    Json.question json = some question ∧
    Wording.read english = some question ∧
    topic.meaning question = some ⟨X, A, reference⟩

namespace Stated

/-- Both texts are what the writers print for the question, so the readers find it. -/
theorem intro (data : Data) (question : Statement)
    (json_text : json = String.ofList (Print.json false data []))
    (json_plain : Print.ascii data = true)
    (json_question : Statement.ofJson data = some question)
    (english_text : english = String.ofList (Print.statement question))
    (english_plain : Print.statementCheck question = true)
    (means : topic.meaning question = some ⟨X, A, reference⟩) :
    Stated topic json english reference :=
  ⟨question, by rw [Json.question, Print.read_json json_text json_plain]; exact json_question,
    Print.read_wording english_text english_plain, means⟩

/-- The same for texts with letters beyond ASCII or with very long words. The kernel runs
both readers, which is slower but rare: names may use other scripts. -/
theorem read (question : Statement)
    (json_question : Json.question json = some question)
    (english_question : Wording.read english = some question)
    (means : topic.meaning question = some ⟨X, A, reference⟩) :
    Stated topic json english reference :=
  ⟨question, json_question, english_question, means⟩

end Stated

/-! ### The tactic `stated`

It runs both readers on the literals to find the question, chooses `Stated.intro`
or `Stated.read` via a fast computable MetaM check (avoiding duplicate kernel
`isDefEq` evaluation), and leaves every equation to the kernel. -/

open Lean Meta Elab Tactic

def Quote.number (n : Nat) : Lean.Expr := mkRawNatLit n

def Quote.integer : Int → Lean.Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (Quote.number n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (Quote.number n)

mutual
def Data.expr : Data → Lean.Expr
  | .word w => mkApp (mkConst ``Data.word) (Quote.number w)
  | .int i => mkApp (mkConst ``Data.int) (Quote.integer i)
  | .bool b => mkApp (mkConst ``Data.bool) (toExpr b)
  | .list xs => mkApp (mkConst ``Data.list) (Items.expr xs)
  | .object fs => mkApp (mkConst ``Data.object) (Fields.expr fs)
def Items.expr : Items → Lean.Expr
  | .nil => mkConst ``Items.nil
  | .cons x xs => mkApp2 (mkConst ``Items.cons) (Data.expr x) (Items.expr xs)
def Fields.expr : Fields → Lean.Expr
  | .nil => mkConst ``Fields.nil
  | .cons n x fs => mkApp3 (mkConst ``Fields.cons) (Quote.number n) (Data.expr x) (Fields.expr fs)
end

def Scope.expr : Scope → Lean.Expr
  | .integer => mkConst ``Scope.integer
  | .ratio => mkConst ``Scope.ratio
  | .observe o => mkApp (mkConst ``Scope.observe) o.expr
  | .result => mkConst ``Scope.result
  | .named ds => mkApp (mkConst ``Scope.named) ds.expr
  | .integers ns => mkApp (mkConst ``Scope.integers) ns.expr
  | .booleans ns => mkApp (mkConst ``Scope.booleans) ns.expr
  | .sets us vs => mkApp2 (mkConst ``Scope.sets) us.expr vs.expr

def Request.expr : Request → Lean.Expr
  | .one => mkConst ``Request.one
  | .unique => mkConst ``Request.unique
  | .all => mkConst ``Request.all
  | .count => mkConst ``Request.count
  | .classify => mkConst ``Request.classify
  | .min c => mkApp (mkConst ``Request.min) c.expr
  | .max c => mkApp (mkConst ``Request.max) c.expr
  | .prove c => mkApp (mkConst ``Request.prove) c.expr

def Statement.expr (q : Statement) : Lean.Expr :=
  mkApp3 (mkConst ``Statement.mk) q.scope.expr q.rule.expr q.request.expr

/-- Computable MetaM mirror of `Print.ascii` / `Print.statementCheck` so `stated`
selects `Stated.intro` vs `Stated.read` without invoking the kernel twice. -/
private def fastIsName (w : Nat) : Bool :=
  w != 0 && (Word.bytes w).all Print.plainLetter

private def fastIsOperator (w : Nat) : Bool :=
  w != 0 && w != w!"allowed" && (Word.bytes w).all Print.smallLetter

mutual
private def fastAscii : Data → Bool
  | .word w => Print.asciiWord w
  | .int _ | .bool _ => true
  | .list xs => fastAsciiItems xs
  | .object fs => fastAsciiFields fs
private def fastAsciiItems : Items → Bool
  | .nil => true
  | .cons x xs => fastAscii x && fastAsciiItems xs
private def fastAsciiFields : Fields → Bool
  | .nil => true
  | .cons n x fs => Print.asciiWord n && fastAscii x && fastAsciiFields fs
end

mutual
private def fastCheck (names : Bool) : Data → Bool
  | .word w => Print.asciiWord w
  | .int _ | .bool _ => true
  | .list xs => if names then fastChain xs else fastCall xs
  | .object _ => false
private def fastChain : Items → Bool
  | .nil => true
  | .cons x xs => fastCheck false x && fastChain xs
private def fastCall : Items → Bool
  | .cons (.word f) xs =>
    if f == w!"var" then
      match xs with
      | .cons (.word v) .nil => fastIsName v
      | _ => false
    else if f == w!"table" then
      match xs with
      | .cons (.list ns) (.cons rows .nil) => fastChain ns && fastAscii rows
      | _ => false
    else
      match Wording.symbols.lookup f with
      | some _ => Wording.several xs && fastChain xs
      | none => fastIsOperator f && fastChain xs
  | _ => false
end

private def fastEnd : Data → Bool
  | .int _ => true
  | .word w => w % 256 == 36 && (Word.bytes (w / 256)).all Print.plainLetter
  | _ => false

private def fastValues : Data → Bool
  | .list xs => fastAsciiItems xs
  | .object (.cons n (.list (.cons a (.cons b .nil))) .nil) =>
    n == w!"range" && fastEnd a && fastEnd b
  | _ => false

private def fastDomains : Fields → Bool
  | .nil => true
  | .cons n d ds => fastIsName n && fastValues d && fastDomains ds

private def fastNames : Items → Bool
  | .nil => true
  | .cons (.word n) ns => fastIsName n && fastNames ns
  | _ => false

private def fastUniverses : Fields → Bool
  | .nil => true
  | .cons n d us => fastIsName n && fastAscii d && fastUniverses us

private def fastVariables : Items → Bool
  | .nil => true
  | .cons (.list (.cons (.word n) xs)) vs => fastIsName n && fastNames xs && fastVariables vs
  | _ => false

private def fastScope (o : Scope) (rule : Data) : Bool :=
  match o with
  | .integer | .ratio => true
  | .observe o => fastCheck false o
  | .result =>
    match Wording.line rule with
    | some t => (Word.bytes t).all (fun c => c < 128)
    | none => false
  | .named ds => fastDomains ds
  | .integers ns | .booleans ns => fastNames ns
  | .sets us vs => fastUniverses us && fastVariables vs

private def fastRequest : Request → Bool
  | .min c | .max c | .prove c => fastCheck false c
  | _ => true

private def fastStatementCheck (q : Statement) : Bool :=
  fastScope q.scope q.rule && fastCheck false q.rule && fastRequest q.request

/-- Proves `Stated topic "json" "english" reference`. -/
elab "stated" : tactic => liftMetaTactic fun goal => goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let (``Stated, #[X, A, topic, json, english, reference]) := target.getAppFnArgs
    | throwError "expected a goal of the form Stated topic json english reference"
  let .lit (.strVal j) := json | throwError "expected the JSON text"
  let .lit (.strVal e) := english | throwError "expected the English text"
  let some data := Json.read j | throwError "the JSON text is not in its canonical form"
  let some question := Wording.read e | throwError "the English text has no reading"
  let same (level : Nat) (type value : Lean.Expr) :=
    mkApp2 (mkConst ``Eq.refl [.ofNat level]) type value
  let some' (level : Nat) (type value : Lean.Expr) :=
    (mkApp (mkConst ``Option [.ofNat level]) type,
      mkApp2 (mkConst ``Option.some [.ofNat level]) type value)
  let (type, found) := some' 0 (mkConst ``Statement) question.expr
  let (type', meant) := some' 1 (mkConst ``Reference)
    (mkApp3 (mkConst ``Reference.mk) X A reference)
  let text (literal : Lean.Expr) := same 1 (mkConst ``String) literal
  let yes := same 1 (mkConst ``Bool) (toExpr true)
  -- Letters beyond ASCII and words of more than 64 characters need the slower reading. The
  -- `$` of a parameter counts.
  if fastAscii data && fastStatementCheck question then
    goal.assign <| mkAppN (mkConst ``Stated.intro)
      #[X, A, topic, json, english, reference, data.expr, question.expr,
        text json, yes, same 1 type found, text english, yes, same 2 type' meant]
  else
    goal.assign <| mkAppN (mkConst ``Stated.read)
      #[X, A, topic, json, english, reference, question.expr,
        same 1 type found, same 1 type found, same 2 type' meant]
  return []

end Problema
