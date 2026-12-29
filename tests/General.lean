import Problema
open Problema Problema.General

noncomputable def library : List Family := [Library.divisors, Library.values, Library.polyroots]

/-- `holds "claim"`: the claim is true. `fails "claim"`: it is false or has no value. -/
macro "holds " claim:str : command => do
  let q := Lean.Syntax.mkStrLit
    s!"\{\"domains\":\{\"x\":[2]},\"where\":true,\"ask\":\"prove\",\"claim\":{claim.getString}}"
  `(example : check library (question% $q) (some [(w!"x", .int 2)]) (some ()) [] =
      some ⟨some true, some true, some true⟩ := by decide +kernel)
macro "fails " claim:str : command => do
  let q := Lean.Syntax.mkStrLit
    s!"\{\"domains\":\{\"x\":[2]},\"where\":true,\"ask\":\"prove\",\"claim\":{claim.getString}}"
  `(example : check library (question% $q) (some [(w!"x", .int 2)]) (some ()) [] =
      some ⟨some true, some false, some false⟩ := by decide +kernel)
/-- `refused "claim"`: the question with this claim has no meaning that a certificate can use. -/
macro "refused " claim:str : command => do
  let q := Lean.Syntax.mkStrLit
    s!"\{\"domains\":\{\"x\":[2]},\"where\":true,\"ask\":\"prove\",\"claim\":{claim.getString}}"
  `(example : known library (question% $q) = false := by decide +kernel)

-- Numbers are exact, and each of them has one form.
holds "[\"eq\",[\"div\",1,3],[\"div\",2,6]]"
holds "[\"eq\",[\"add\",[\"div\",1,2],[\"div\",1,2]],1]"
holds "[\"eq\",[\"mul\",[\"div\",2,3],3,[\"var\",\"x\"]],4]"
holds "[\"eq\",[\"sub\",[\"div\",1,2],1],[\"div\",-1,2]]"
holds "[\"eq\",[\"neg\",[\"div\",1,2]],[\"div\",1,-2]]"
holds "[\"eq\",[\"abs\",[\"div\",-3,2]],[\"div\",3,2]]"
holds "[\"eq\",[\"min\",[\"div\",1,2],[\"div\",1,3]],[\"div\",1,3]]"
holds "[\"eq\",[\"max\",[\"div\",1,2],1],1]"
holds "[\"lt\",[\"div\",1,3],[\"div\",1,2]]"
fails "[\"lt\",[\"div\",1,2],[\"div\",2,4]]"
holds "[\"le\",[\"div\",1,2],[\"div\",2,4]]"
-- The remainder is never negative. Rounding goes down.
holds "[\"eq\",[\"mod\",-7,3],2]"
holds "[\"eq\",[\"mod\",7,-3],1]"
holds "[\"eq\",[\"floor\",[\"div\",-1,2]],-1]"
-- Powers have integer exponents. An empty product is 1.
holds "[\"eq\",[\"pow\",2,-2],[\"div\",1,4]]"
holds "[\"eq\",[\"pow\",[\"div\",-1,2],3],[\"div\",-1,8]]"
holds "[\"eq\",[\"pow\",0,0],1]"

-- Something without a value is not equal to itself, and not different from anything.
fails "[\"eq\",[\"div\",1,0],[\"div\",1,0]]"
fails "[\"ne\",[\"div\",1,0],3]"
fails "[\"eq\",[\"mod\",5,0],[\"mod\",5,0]]"
fails "[\"eq\",[\"mod\",[\"div\",5,2],2],[\"mod\",[\"div\",5,2],2]]"
fails "[\"eq\",[\"pow\",0,-1],[\"pow\",0,-1]]"
fails "[\"eq\",[\"pow\",4,[\"div\",1,2]],[\"pow\",4,[\"div\",1,2]]]"
fails "[\"eq\",[\"add\",1,true],[\"add\",1,true]]"
fails "[\"not\",[\"eq\",[\"div\",1,0],1]]"
-- One part can decide `and`, `or` and `implies`, on either side.
holds "[\"or\",[\"eq\",[\"div\",1,0],1],true]"
holds "[\"or\",true,[\"eq\",[\"div\",1,0],1]]"
holds "[\"not\",[\"and\",[\"eq\",[\"div\",1,0],1],false]]"
holds "[\"implies\",false,[\"eq\",[\"div\",1,0],1]]"
holds "[\"implies\",[\"eq\",[\"div\",1,0],1],true]"
fails "[\"implies\",[\"eq\",[\"div\",1,0],1],false]"
fails "[\"and\",[\"eq\",[\"div\",1,0],1],true]"
-- Only the selected part of a choice needs a value.
holds "[\"eq\",[\"if\",true,1,[\"div\",1,0]],1]"
holds "[\"eq\",[\"if\",false,[\"div\",1,0],\"red\"],\"red\"]"
fails "[\"eq\",[\"if\",[\"eq\",[\"div\",1,0],1],1,1],1]"
holds "[\"eq\",[\"when\",true,3],3]"
fails "[\"eq\",[\"when\",false,3],3]"

-- Labels, truth values and numbers are never equal to each other. Labels have no order.
holds "[\"ne\",\"red\",\"tan\"]"
holds "[\"ne\",\"red\",1]"
holds "[\"ne\",true,1]"
fails "[\"lt\",\"red\",\"tan\"]"
holds "[\"distinct\",1,true,\"red\",[\"div\",1,2]]"
fails "[\"distinct\",1,[\"div\",2,2]]"
fails "[\"distinct\",1,[\"div\",1,0]]"
holds "[\"table\",[[\"var\",\"x\"],\"red\"],[[1,\"red\"],[2,\"red\"]]]"
fails "[\"table\",[[\"var\",\"x\"],\"red\"],[[1,\"red\"],[2,\"tan\"]]]"
holds "[\"not\",[\"table\",[true],[[1],[\"red\"]]]]"

-- Questions about other unknowns.
holds "[\"eq\",[\"count\",{\"d\":{\"range\":[1,12]}},[\"eq\",[\"mod\",12,[\"var\",\"d\"]],0]],6]"
holds "[\"eq\",[\"sum\",{\"k\":{\"range\":[1,3]}},true,[\"div\",1,[\"var\",\"k\"]]],[\"div\",11,6]]"
holds "[\"eq\",[\"sum\",{\"k\":{\"range\":[3,1]}},true,[\"var\",\"k\"]],0]"
holds "[\"eq\",[\"product\",{\"k\":{\"range\":[3,1]}},true,[\"var\",\"k\"]],1]"
fails "[\"eq\",[\"min\",{\"k\":{\"range\":[3,1]}},true,[\"var\",\"k\"]],[\"var\",\"x\"]]"
-- Rows without a value take no part in a minimum, but a sum needs all of them.
holds "[\"eq\",[\"min\",{\"k\":[0,1,2]},true,[\"div\",1,[\"var\",\"k\"]]],[\"div\",1,2]]"
fails "[\"eq\",[\"sum\",{\"k\":[0,1,2]},true,[\"div\",1,[\"var\",\"k\"]]],[\"div\",3,2]]"
holds "[\"eq\",[\"max\",{\"k\":[0,1,2]},true,[\"div\",1,[\"var\",\"k\"]]],1]"
-- A domain is a set of values. A part without a value adds nothing to it.
holds "[\"eq\",[\"count\",{\"k\":[1,1,2]},true],2]"
holds "[\"eq\",[\"count\",{\"k\":[[\"div\",1,2],[\"div\",2,4],0]},true],2]"
holds "[\"eq\",[\"count\",{\"k\":[[\"div\",1,0],1]},true],1]"
holds "[\"eq\",[\"count\",{\"k\":{\"range\":[[\"div\",1,2],[\"div\",7,2]]}},true],3]"
holds "[\"eq\",[\"count\",{\"k\":{\"range\":[1,[\"div\",1,0]]}},true],0]"
-- A domain can use the other names, in any order.
holds "[\"eq\",[\"count\",{\"a\":{\"range\":[1,3]},\"b\":{\"range\":[1,[\"var\",\"a\"]]}},true],6]"
holds "[\"eq\",[\"count\",{\"b\":{\"range\":[1,[\"var\",\"a\"]]},\"a\":{\"range\":[1,3]}},true],6]"
holds "[\"eq\",[\"count\",{\"b\":{\"range\":[1,[\"var\",\"x\"]]}},true],2]"
-- `unique` takes a value at the only solution. `prove` and `exists` are true or false.
holds "[\"eq\",[\"unique\",{\"k\":{\"range\":[0,9]}},[\"eq\",[\"mul\",[\"var\",\"k\"],2],6],[\"add\",[\"var\",\"k\"],1]],4]"
fails "[\"eq\",[\"unique\",{\"k\":[-1,1]},[\"eq\",[\"mul\",[\"var\",\"k\"],[\"var\",\"k\"]],1],1],1]"
holds "[\"not\",[\"prove\",{\"k\":[0]},true,[\"eq\",[\"div\",1,[\"var\",\"k\"]],1]]]"
holds "[\"prove\",{\"k\":[]},true,false]"
holds "[\"not\",[\"exists\",{\"k\":[]},true]]"

-- A family is its only distinct result.
holds "[\"eq\",[\"divisors\",[\"gcd\",12,18]],6]"
holds "[\"eq\",[\"divisors\",[\"gcd\",12,18],[\"gcd\",6,0]],6]"
fails "[\"eq\",[\"divisors\",[\"gcd\",12,18],[\"lcm\",4,6]],6]"
fails "[\"eq\",[\"values\",[\"div\",1,0]],[\"values\",[\"div\",1,0]]]"
holds "[\"eq\",[\"divisors\",[\"gcd\",[\"var\",\"x\"],4]],2]"
holds "[\"eq\",[\"count\",{\"d\":{\"from\":[\"divisors\",[\"gcd\",12,18],[\"lcm\",4,6]]}},true],2]"

-- What is not said clearly has no meaning.
refused "[\"eq\",[\"var\",\"y\"],1]"
refused "[\"exists\",{\"x\":[1]},true]"
refused "[\"exists\",{\"k\":[1],\"k\":[2]},true]"
refused "[\"and\",true]"
refused "[\"add\",1]"
refused "[\"sub\",3,2,1]"
refused "[\"sqrt\",4]"
refused "[\"linsolve\",1]"
refused "[\"divisors\",[\"lgcd\",12,18]]"
refused "[\"count\",{\"k\":[1]},true,1]"
refused "[\"sum\",{\"k\":[1]},true]"
refused "[\"count\",{\"k\":\"real\"},true]"
refused "[\"count\",{\"k\":{\"range\":[1,2,3]}},true]"
refused "[\"count\",{\"k\":{\"range\":[1,2],\"from\":[\"divisors\"]}},true]"
refused "[1,2]"
refused "[]"
refused "{}"

/-! ### Whole questions -/

/-- The verdict on a question: covered, coherent and valid. -/
macro "judged " q:str w:term ", " a:term ", " hints:term " is " x:term : command =>
  `(example : check library (question% $q) $w $a $hints = some $x := by decide +kernel)

-- A solution without a cost takes no part. Ties are decided by the next number.
judged "{\"domains\":{\"a\":{\"range\":[-3,3]}},\"where\":true,\"ask\":\"min\",\"cost\":[\"div\",1,[\"var\",\"a\"]]}"
  some [(w!"a", .int 1)], some [(w!"a", .int (-1))], [] is ⟨some true, some true, some true⟩
judged "{\"domains\":{\"a\":{\"range\":[-3,3]}},\"where\":true,\"ask\":\"min\",\"cost\":[\"div\",1,[\"var\",\"a\"]]}"
  some [(w!"a", .int 0)], some [(w!"a", .int 0)], [] is ⟨some false, some true, some false⟩
judged "{\"domains\":{\"a\":{\"range\":[-3,3]}},\"where\":true,\"ask\":\"max\",\"cost\":[\"tuple\",[\"abs\",[\"var\",\"a\"]],[\"var\",\"a\"]]}"
  none, some [(w!"a", .int 3)], [] is ⟨some false, some true, some true⟩
judged "{\"domains\":{\"a\":{\"range\":[-3,3]}},\"where\":true,\"ask\":\"max\",\"cost\":[\"tuple\",[\"abs\",[\"var\",\"a\"]],[\"var\",\"a\"]]}"
  none, some [(w!"a", .int (-3))], [] is ⟨some false, some true, some false⟩
judged "{\"domains\":{\"a\":[0]},\"where\":true,\"ask\":\"min\",\"cost\":[\"div\",1,[\"var\",\"a\"]]}"
  none, none, [] is ⟨some true, some false, none⟩
-- A list of solutions has each of them once.
judged "{\"domains\":{\"a\":[1,2],\"b\":[[\"var\",\"a\"],2]},\"where\":true,\"ask\":\"all\"}"
  none, some [[(w!"a", .int 1), (w!"b", .int 1)], [(w!"a", .int 1), (w!"b", .int 2)], [(w!"a", .int 2), (w!"b", .int 2)]],
  [] is ⟨some false, some true, some true⟩
judged "{\"domains\":{\"a\":[1,2]},\"where\":true,\"ask\":\"count\"}"
  none, some (some 2), [] is ⟨some false, some true, some true⟩
judged "{\"domains\":{\"a\":[1,2]},\"where\":true,\"ask\":\"classify\"}"
  none, some .boundedMany, [] is ⟨some false, some true, some true⟩
-- Rows decide questions about domains without an end. Nothing else does.
judged "{\"domains\":{\"q\":\"rational\"},\"where\":[\"eq\",[\"mul\",[\"var\",\"q\"],[\"var\",\"q\"]],[\"div\",4,9]],\"ask\":\"one\"}"
  some [(w!"q", .ratio (mkRat 2 3))], some [(w!"q", .ratio (mkRat (-2) 3))], [] is ⟨some true, none, some true⟩
judged "{\"domains\":{\"q\":\"rational\"},\"where\":[\"eq\",[\"mul\",[\"var\",\"q\"],[\"var\",\"q\"]],[\"div\",4,9]],\"ask\":\"one\"}"
  none, none, [[(w!"q", .ratio (mkRat 2 3))]] is ⟨none, some true, none⟩
judged "{\"domains\":{\"q\":\"rational\"},\"where\":[\"eq\",[\"mul\",[\"var\",\"q\"],[\"var\",\"q\"]],[\"div\",4,9]],\"ask\":\"unique\"}"
  none, none, [[(w!"q", .ratio (mkRat 2 3))], [(w!"q", .ratio (mkRat (-2) 3))]] is ⟨none, some false, none⟩
judged "{\"domains\":{\"q\":\"integer\"},\"where\":[\"eq\",[\"mul\",[\"var\",\"q\"],[\"var\",\"q\"]],[\"div\",4,9]],\"ask\":\"one\"}"
  some [(w!"q", .ratio (mkRat 2 3))], some [(w!"q", .int 0)], [] is ⟨some false, none, some false⟩

/-! ### Certificates and the dictionary -/

-- Both texts of a certificate ask the same question. Other texts are refused.
noncomputable def squares : Statement :=
  question% "{\"domains\":{\"q\":\"rational\"},\"where\":[\"eq\",[\"mul\",[\"var\",\"q\"],[\"var\",\"q\"]],[\"div\",4,9]],\"ask\":\"one\"}"
theorem squares_known : known library squares = true := by decide +kernel
example : Posed library
    "{\"domains\":{\"q\":\"rational\"},\"where\":[\"eq\",[\"mul\",[\"var\",\"q\"],[\"var\",\"q\"]],[\"div\",4,9]],\"ask\":\"one\"}"
    "Choose a value for each name. A condition without a value does not hold.\nLet $q range over the rational numbers.\nRequire (($q * $q) = (4 / 9)).\nFind one solution."
    (sense squares_known) := by posed squares_known
/-- error: (kernel) application type mismatch -/
#guard_msgs (substring := true) in
example : Posed library
    "{\"domains\":{\"q\":\"rational\"},\"where\":[\"eq\",[\"mul\",[\"var\",\"q\"],[\"var\",\"q\"]],[\"div\",4,9]],\"ask\":\"one\"}"
    "Choose a value for each name. A condition without a value does not hold.\nLet $q range over the integers.\nRequire (($q * $q) = (4 / 9)).\nFind one solution."
    (sense squares_known) := by posed squares_known

-- A question that the dictionary can read has the same answers in the general language.
local instance : Parameters := ⟨[]⟩
example {ds : Fields} {rule c : Data} {R : Reference} {n : Meaning Env Env}
    (old : Reading.domains ⟨.named ds, rule, .min c⟩ = some R)
    (new : meaning library ⟨.named ds, rule, .min c⟩ = some n) :
    ∃ (ks : List Reading.Kind) (m : Meaning (Reading.Row ks) (Reading.Row ks)), R = ⟨_, _, m⟩ ∧
      ∀ x y, Agree.Written (General.Fields.names ds) ks x y → (m.problem.valid x ↔ n.problem.valid y) :=
  have ⟨ks, m, same, _, _, _, valid⟩ := Agree.agreement old new
  ⟨ks, m, same, valid⟩
