import Problema
open Problema Problema.General

noncomputable def library : Tools := ⟨[Solver.divisors, Solver.values, Solver.polyroots], [], []⟩

/-- `holds "claim"`: the claim is true. `fails "claim"`: it is false or has no value. -/
macro "holds " claim:str : command => do
  let q := Lean.Syntax.mkStrLit
    s!"\{\"domains\":\{\"x\":[2]},\"where\":true,\"ask\":\"prove\",\"claim\":{claim.getString}}"
  `(example : check library [] (question% $q) (some [(w!"x", .int 2)]) (some ()) [] =
      some ⟨some true, some true, some true⟩ := by decide +kernel)
macro "fails " claim:str : command => do
  let q := Lean.Syntax.mkStrLit
    s!"\{\"domains\":\{\"x\":[2]},\"where\":true,\"ask\":\"prove\",\"claim\":{claim.getString}}"
  `(example : check library [] (question% $q) (some [(w!"x", .int 2)]) (some ()) [] =
      some ⟨some true, some false, some false⟩ := by decide +kernel)
/-- `refused "claim"`: the question with this claim has no meaning that a certificate can use. -/
macro "refused " claim:str : command => do
  let q := Lean.Syntax.mkStrLit
    s!"\{\"domains\":\{\"x\":[2]},\"where\":true,\"ask\":\"prove\",\"claim\":{claim.getString}}"
  `(example : known library [] (question% $q) = false := by decide +kernel)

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
holds "[\"eq\",[\"if\",false,[\"div\",1,0],3],3]"
holds "[\"eq\",[\"if\",[\"lt\",1,2],\"red\",\"tan\"],\"red\"]"
fails "[\"eq\",[\"if\",[\"eq\",[\"div\",1,0],1],1,1],1]"
holds "[\"eq\",[\"when\",true,3],3]"
fails "[\"eq\",[\"when\",false,3],3]"

-- Labels and truth values can only be equal or not.
holds "[\"ne\",\"red\",\"tan\"]"
holds "[\"eq\",[\"lt\",1,2],true]"
holds "[\"distinct\",\"red\",\"tan\",\"Red\"]"
holds "[\"distinct\",1,2,[\"div\",1,2]]"
fails "[\"distinct\",1,[\"div\",2,2]]"
fails "[\"distinct\",1,[\"div\",1,0]]"
holds "[\"table\",[[\"var\",\"x\"],\"red\"],[[1,\"red\"],[2,\"red\"]]]"
fails "[\"table\",[[\"var\",\"x\"],\"red\"],[[1,\"red\"],[2,\"tan\"]]]"
holds "[\"not\",[\"table\",[true],[[false]]]]"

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
holds "[\"eq\",[\"count\",{\"d\":{\"from\":[\"divisors\",[\"gcd\",12,18],[\"lcm\",4,6]]}},true],2]"

/-! ### Questions without a meaning -/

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
-- Without a name, a question inside another would only repeat its rule.
refused "[\"exists\",{},true]"
refused "[\"eq\",[\"count\",{},true],1]"
refused "[\"eq\",[\"unique\",{},true,1],1]"
refused "[\"count\",{\"k\":\"real\"},true]"
refused "[\"count\",{\"k\":{\"range\":[1,2,3]}},true]"
refused "[\"count\",{\"k\":{\"range\":[1,2],\"from\":[\"divisors\"]}},true]"
refused "[1,2]"
refused "[]"
refused "{}"
-- A condition is true or false. It is no number and no label.
refused "1"
refused "\"true\""
refused "[\"divisors\",[\"gcd\",12,18]]"
refused "[\"not\",1]"
refused "[\"and\",true,[\"var\",\"x\"]]"
refused "[\"implies\",[\"divisors\",[\"coprime\",5,6]],true]"
refused "[\"exists\",{\"k\":[1]},1]"
refused "[\"eq\",[\"count\",{\"k\":[1]},\"red\"],1]"
refused "[\"eq\",[\"if\",1,2,3],2]"
-- Only values of one kind can be compared, and only numbers have an order and a sum.
refused "[\"eq\",[\"add\",1,true],[\"add\",1,true]]"
refused "[\"ne\",\"red\",1]"
refused "[\"ne\",true,1]"
refused "[\"lt\",\"red\",\"tan\"]"
refused "[\"distinct\",1,true]"
refused "[\"eq\",[\"if\",false,1,\"red\"],\"red\"]"
refused "[\"table\",[[\"var\",\"x\"]],[[\"red\"]]]"
refused "[\"table\",[[\"var\",\"x\"]],[[1,2]]]"
refused "[\"eq\",[\"count\",{\"k\":[\"red\",1]},true],2]"
refused "[\"eq\",[\"count\",{\"k\":{\"range\":[1,\"red\"]}},true],2]"
refused "[\"eq\",[\"sum\",{\"k\":[\"red\"]},true,[\"var\",\"k\"]],1]"
refused "[\"eq\",[\"max\",{\"k\":[true]},true,[\"var\",\"k\"]],true]"
-- `$` marks a parameter of the dictionary, and a label has letters that everyone can tell apart.
refused "[\"eq\",\"$x\",\"$x\"]"
refused "[\"eq\",\"r\u00e9d\",\"red\"]"
refused "[\"eq\",\"\",\"red\"]"
refused "[\"eq\",\"a\nb\",\"red\"]"

/-! ### Calls of the wrong shape -/

/-- Families whose arguments have to fit together. -/
noncomputable def shaped : Tools := ⟨[Solver.linsolve, Solver.spectrum, Solver.nonlinear,
  Solver.polysys, Solver.polynomial, Solver.ringpoly, Solver.trigpoly, Solver.fieldsolve,
  Solver.recurrence, Solver.finitegroups, Solver.topology, Solver.measure, Solver.induction,
  Solver.probabilities, Solver.moments, Solver.regression, Solver.estimation, Solver.regions,
  Solver.signs, Solver.rotations, Solver.evolution], [], []⟩

/-- `shape "call" "call"`: a family reads the first call and refuses the second. -/
macro "shape " right:str wrong:str : command => do
  let q (s : Lean.TSyntax `str) := Lean.Syntax.mkStrLit
    s!"\{\"domains\":\{\"x\":[2]},\"where\":true,\"ask\":\"prove\",\"claim\":[\"eq\",{s.getString},1]}"
  `(example : known shaped [] (question% $(q right)) = true := by decide +kernel
    example : known shaped [] (question% $(q wrong)) = false := by decide +kernel)

-- An equation lists its right-hand side and one coefficient for each unknown.
shape "[\"linsolve\",2,[\"equations\",[\"equation\",2,1,1]],[\"rank\"]]"
  "[\"linsolve\",2,[\"equations\",[\"equation\",2,1]],[\"rank\"]]"
shape "[\"linsolve\",2,[\"equations\",[\"equation\",2,1,1]],[\"specified\",0,[\"values\",1,1]]]"
  "[\"linsolve\",2,[\"equations\",[\"equation\",2,1,1]],[\"specified\",0,[\"values\",1]]]"
-- A matrix has two rows of two entries, and a conic has six coefficients.
shape "[\"spectrum\",[\"matrix\",[\"row\",0,1],[\"row\",1,0]],[\"eigenvalues\"]]"
  "[\"spectrum\",[\"matrix\",[\"row\",0,1],[\"row\",1]],[\"eigenvalues\"]]"
shape "[\"nonlinear\",[\"line\",1,4],[\"equations\",[\"conic\",0,1,0,0,0,1]],[\"project\",1,0,0]]"
  "[\"nonlinear\",[\"line\",1,4],[\"equations\",[\"conic\",0,1,0,0,0]],[\"project\",1,0,0]]"
-- The k-th row has one exponent for each coordinate before it.
shape "[\"polysys\",[\"triangular\",[\"monic\",-2,0],[\"monic\",[\"sparse\",[\"term\",-1,1]],0]],[\"zeros\"],[\"sparse\",[\"term\",1,0,1]]]"
  "[\"polysys\",[\"triangular\",[\"monic\",-2,0],[\"monic\",[\"sparse\",[\"term\",-1,0,1]],0]],[\"zeros\"],[\"sparse\",[\"term\",1,0,1]]]"
shape "[\"polysys\",[\"triangular\",[\"monic\",-2,0]],[\"zeros\"],[\"sparse\",[\"term\",1,1]]]"
  "[\"polysys\",[\"triangular\",[\"monic\",-2,0]],[\"zeros\"],[\"sparse\",[\"term\",1,1,1]]]"
-- A polynomial has one value for each variable, and a circle has two coordinates.
shape "[\"polynomial\",2,[\"monomial\",1,0],[\"evaluate\",1,2]]"
  "[\"polynomial\",2,[\"monomial\",1,0],[\"evaluate\",1]]"
shape "[\"ringpoly\",[\"residues\",6],[\"part\",0],1,[\"monomial\",1],[\"evaluate\",5]]"
  "[\"ringpoly\",[\"residues\",6],[\"part\",0],1,[\"monomial\",1],[\"evaluate\"]]"
shape "[\"trigpoly\",1,[\"sin\",1],[\"evaluate\",[\"circle\",0,1]]]"
  "[\"trigpoly\",1,[\"sin\",1],[\"evaluate\"]]"
shape "[\"trigpoly\",1,[\"sin\",1],[\"evaluate\",[\"circle\",0,1]]]"
  "[\"trigpoly\",1,[\"sin\",1],[\"evaluate\",[\"circle\",0]]]"
-- The reported coordinate exists.
shape "[\"ringpoly\",[\"residues\",6],[\"part\",0],1,[\"monomial\",1],[\"evaluate\",5]]"
  "[\"ringpoly\",[\"residues\",6],[\"part\",1],1,[\"monomial\",1],[\"evaluate\",5]]"
shape "[\"fieldsolve\",[\"adjoin\",[\"rationals\"],-2,0],[\"part\",1],1,[\"equations\",[\"equation\",1,[\"root\"]]],[\"solution\",0]]"
  "[\"fieldsolve\",[\"adjoin\",[\"rationals\"],-2,0],[\"part\",2],1,[\"equations\",[\"equation\",1,[\"root\"]]],[\"solution\",0]]"
-- A recurrence has one row for each initial value.
shape "[\"recurrence\",[\"initial\",0,1],[\"step\",[\"affine\",0,0,1],[\"affine\",0,1,1]],[\"at\",8,[\"affine\",0,1,0]]]"
  "[\"recurrence\",[\"initial\",0,1],[\"step\",[\"affine\",0,0,1]],[\"at\",8,[\"affine\",0,1,0]]]"
shape "[\"recurrence\",[\"initial\",0,1],[\"step\",[\"affine\",0,0,1],[\"affine\",0,1,1]],[\"at\",8,[\"affine\",0,1,0]]]"
  "[\"recurrence\",[\"initial\",0,1],[\"step\",[\"affine\",0,0,1],[\"affine\",0,1,1]],[\"at\",8,[\"affine\",0,1]]]"
-- A map gives an image to every element, and a function gives a value to every point.
shape "[\"finitegroups\",[\"cayley\",[\"row\",0,1],[\"row\",1,0]],[\"kernel\",[\"cayley\",[\"row\",0]],[\"map\",0,0]]]"
  "[\"finitegroups\",[\"cayley\",[\"row\",0,1],[\"row\",1,0]],[\"kernel\",[\"cayley\",[\"row\",0]],[\"map\",0]]]"
shape "[\"topology\",[\"space\",2,[\"points\",0]],[\"members\",[\"sublevel\",1,[\"values\",0,2]]]]"
  "[\"topology\",[\"space\",2,[\"points\",0]],[\"members\",[\"sublevel\",1,[\"values\",0]]]]"
shape "[\"measure\",[\"space\",2,[\"points\",0]],[\"weights\",1,1],[\"integrate\",[\"values\",1,1]]]"
  "[\"measure\",[\"space\",2,[\"points\",0]],[\"weights\",1,1,1],[\"integrate\",[\"values\",1,1]]]"
shape "[\"measure\",[\"space\",2,[\"points\",0]],[\"weights\",1,1],[\"measurable\",[\"values\",1,1]]]"
  "[\"measure\",[\"space\",2,[\"points\",0]],[\"weights\",1,1],[\"measurable\",[\"values\",1]]]"
shape "[\"induction\",[\"rules\",2,[\"rule\",1,[\"premises\",0]]],[\"project\",[\"values\",1,0]]]"
  "[\"induction\",[\"rules\",2,[\"rule\",1,[\"premises\",0]]],[\"project\",[\"values\",1]]]"
-- An event names outcomes that exist, and a variable has a value for each outcome.
-- Coefficients are counted from 1.
shape "[\"probabilities\",[\"weights\",1,2],[\"chance\",[\"event\",1]]]"
  "[\"probabilities\",[\"weights\",1,2],[\"chance\",[\"event\",2]]]"
shape "[\"moments\",[\"weights\",1,1],[\"variance\",[\"values\",0,2]]]"
  "[\"moments\",[\"weights\",1,1],[\"variance\",[\"values\",0]]]"
shape "[\"regression\",[\"weights\",1,1],[\"values\",1,2],[\"values\",2,4],[\"slope\"]]"
  "[\"regression\",[\"weights\",1,1],[\"values\",1,2],[\"values\",2],[\"slope\"]]"
shape "[\"regression\",[\"weights\",1,1],[\"predictors\",[\"values\",1,2]],[\"values\",2,4],[\"predict\",3]]"
  "[\"regression\",[\"weights\",1,1],[\"predictors\",[\"values\",1,2]],[\"values\",2,4],[\"predict\",3,4]]"
shape "[\"estimation\",[\"average\",2,[\"sample\",[\"weights\",1,1],[\"values\",0,1]]],[\"support\"]]"
  "[\"estimation\",[\"average\",2,[\"sample\",[\"weights\",1,1],[\"values\",0]]],[\"support\"]]"
shape "[\"regression\",[\"weights\",1,1],[\"predictors\",[\"values\",1,2]],[\"values\",2,4],[\"coefficient\",1]]"
  "[\"regression\",[\"weights\",1,1],[\"predictors\",[\"values\",1,2]],[\"values\",2,4],[\"coefficient\",0]]"
-- A box has as many upper as lower ends, and a position has one entry for each axis.
shape "[\"regions\",[\"lowers\",0,0],[\"uppers\",4,4],0,5,[\"position\",0,0]]"
  "[\"regions\",[\"lowers\",0,0],[\"uppers\",4],0,5,[\"position\",0,0]]"
shape "[\"regions\",[\"lowers\",0,0],[\"uppers\",4,4],0,5,[\"position\",0,0]]"
  "[\"regions\",[\"lowers\",0,0],[\"uppers\",4,4],0,5,[\"position\",0]]"
-- A root occurs at least once.
shape "[\"signs\",[\"nonpositive\",1,[\"roots\",[\"root\",0,1]],[\"roots\"]],[\"least\",[\"atleast\",1]]]"
  "[\"signs\",[\"nonpositive\",1,[\"roots\",[\"root\",0,0]],[\"roots\"]],[\"least\",[\"atleast\",1]]]"
-- The first equation between waves has solutions that are single points.
shape "[\"rotations\",[\"closed\",0,1],[\"eq\",[\"sin\",2,0],[\"sin\",1,0]]]"
  "[\"rotations\",[\"closed\",0,1],[\"eq\",[\"sin\",[\"div\",1,2],0],[\"sin\",1,0]]]"
shape "[\"rotations\",[\"closed\",0,1],[\"eq\",[\"sin\",2,0],[\"sin\",1,0]]]"
  "[\"rotations\",[\"closed\",0,1],[\"eq\",[\"sin\",1,0],[\"sin\",-1,0]]]"
-- Each unknown has one equation. Its right side uses lower time derivatives.
shape "[\"evolution\",[\"system\",[\"start\",0],[\"space\",\"z\"],[\"equation\",[\"d\",\"u\",\"t\"],[\"d\",\"u\",\"z\"],[\"initial\",\"z\"]]],[\"at\",[\"point\",3],\"u\"]]"
  "[\"evolution\",[\"system\",[\"start\",0],[\"space\",\"z\"],[\"equation\",[\"d\",\"u\",\"t\"],[\"d\",\"u\",\"z\"],[\"initial\",\"z\"]],[\"equation\",[\"d\",\"u\",\"t\"],[\"d\",\"u\",\"z\"],[\"initial\",\"z\"]]],[\"at\",[\"point\",3],\"u\"]]"
shape "[\"evolution\",[\"system\",[\"start\",0],[\"space\",\"z\"],[\"equation\",[\"d\",\"u\",\"t\"],[\"d\",\"u\",\"z\"],[\"initial\",\"z\"]]],[\"at\",[\"point\",3],\"u\"]]"
  "[\"evolution\",[\"system\",[\"start\",0],[\"space\",\"z\"],[\"equation\",[\"d\",\"u\",\"t\"],[\"d\",\"u\",\"t\"],[\"initial\",\"z\"]]],[\"at\",[\"point\",3],\"u\"]]"
shape "[\"evolution\",[\"system\",[\"start\",0],[\"space\",\"z\"],[\"equation\",[\"d\",\"u\",\"t\"],[\"d\",\"u\",\"z\"],[\"initial\",\"z\"]]],[\"at\",[\"point\",3],\"u\"]]"
  "[\"evolution\",[\"system\",[\"start\",0],[\"space\",\"z\"],[\"equation\",[\"d\",\"u\",\"t\"],[\"d\",\"u\",\"z\"],[\"initial\",\"z\"]]],[\"at\",[\"point\",3,4],\"u\"]]"
shape "[\"evolution\",[\"system\",[\"start\",0],[\"space\",\"z\"],[\"equation\",[\"d\",\"u\",\"t\"],[\"d\",\"u\",\"z\"],[\"initial\",\"z\"]]],[\"at\",[\"point\",3],[\"d\",\"u\",\"z\"]]]"
  "[\"evolution\",[\"system\",[\"start\",0],[\"space\",\"z\"],[\"equation\",[\"d\",\"u\",\"t\"],[\"d\",\"u\",\"z\"],[\"initial\",\"z\"]]],[\"at\",[\"point\",3],[\"d\",\"u\"]]]"

-- A name has letters and digits only.
shape "[\"evolution\",[\"system\",[\"start\",0],[\"space\",\"z\"],[\"equation\",[\"d\",\"u\",\"t\"],[\"d\",\"u\",\"z\"],[\"initial\",\"z\"]]],[\"at\",[\"point\",3],\"u\"]]"
  "[\"evolution\",[\"system\",[\"start\",0],[\"space\",\"x_1\"],[\"equation\",[\"d\",\"u\",\"t\"],[\"d\",\"u\",\"x_1\"],[\"initial\",\"x_1\"]]],[\"at\",[\"point\",3],\"u\"]]"
-- A right side without a value makes the results undefined. That is no wrong shape.
shape "[\"evolution\",[\"system\",[\"start\",0],[\"equation\",[\"d\",\"u\",\"t\"],[\"div\",1,0],[\"initial\",1]]],[\"at\",\"u\"]]"
  "[\"evolution\",[\"system\",[\"start\",0],[\"equation\",[\"d\",\"u\",\"t\"],[\"d\",\"u\",\"t\"],[\"initial\",1]]],[\"at\",\"u\"]]"
-- Only a field has a division, and only the points of a finite ring can be tried.
shape "[\"ringpoly\",[\"modulo\",5],[\"part\",0],1,[\"monomial\",1],[\"evaluate\",[\"div\",4,2]]]"
  "[\"ringpoly\",[\"residues\",6],[\"part\",0],1,[\"monomial\",1],[\"evaluate\",[\"div\",4,2]]]"
shape "[\"ringpoly\",[\"rationals\"],[\"part\",0],1,[\"mul\",[\"div\",1,2],[\"monomial\",1]],[\"coefficient\",1]]"
  "[\"ringpoly\",[\"integers\"],[\"part\",0],1,[\"mul\",[\"div\",1,2],[\"monomial\",1]],[\"coefficient\",1]]"
shape "[\"ringpoly\",[\"residues\",6],[\"part\",0],1,[\"monomial\",1],[\"functional\",[\"monomial\",1]]]"
  "[\"ringpoly\",[\"integers\"],[\"part\",0],1,[\"monomial\",1],[\"functional\",[\"monomial\",1]]]"

/-- Rows with which a family can show that it understands its arguments. -/
def rows : List Env := (List.range 11).map fun n =>
  [(w!"n", .int (Int.ofNat n)), (w!"k", .int (Int.ofNat n))]

/-- `meaningless "domains" "rule" "request"`: this question has no meaning. -/
macro "meaningless " domains:str rule:str request:str : command => do
  let q := Lean.Syntax.mkStrLit
    s!"\{\"domains\":{domains.getString},\"where\":{rule.getString},{request.getString}}"
  `(example : known library rows (question% $q) = false := by decide +kernel)
/-- `sensible "domains" "rule" "request"`: this question has a meaning. -/
macro "sensible " domains:str rule:str request:str : command => do
  let q := Lean.Syntax.mkStrLit
    s!"\{\"domains\":{domains.getString},\"where\":{rule.getString},{request.getString}}"
  `(example : known library rows (question% $q) = true := by decide +kernel)

-- Values that depend on each other in a circle are no values.
meaningless "{\"a\":[[\"var\",\"a\"]]}" "true" "\"ask\":\"one\""
meaningless "{\"a\":[[\"var\",\"b\"]],\"b\":[[\"var\",\"a\"]]}" "true" "\"ask\":\"one\""
meaningless "{\"a\":[1,[\"count\",{\"c\":[[\"var\",\"b\"]]},true]],\"b\":[[\"var\",\"a\"]]}" "true" "\"ask\":\"one\""
sensible "{\"a\":[[\"var\",\"b\"]],\"b\":[[\"var\",\"c\"]],\"c\":[1,2]}" "true" "\"ask\":\"one\""
meaningless "{\"a\":[[\"count\",{\"b\":[1]},[\"eq\",[\"var\",\"b\"],1]]],\"b\":[[\"var\",\"a\"]]}" "true" "\"ask\":\"one\""
-- Names are ASCII letters, digits and `_`. They do not look like a part of the text.
sensible "{\"a_1\":[1]}" "true" "\"ask\":\"count\""
sensible "{\"A\":[1]}" "true" "\"ask\":\"count\""
sensible "{\"_\":[1]}" "true" "\"ask\":\"count\""
meaningless "{\"1a\":[1]}" "true" "\"ask\":\"count\""
meaningless "{\"\":[1]}" "true" "\"ask\":\"count\""
meaningless "{\"a b\":[1]}" "true" "\"ask\":\"count\""
meaningless "{\"$a\":[1]}" "true" "\"ask\":\"count\""
meaningless "{\"a.b\":[1]}" "true" "\"ask\":\"count\""
meaningless "{\"x\u00a0range\u00a0over\":[1]}" "true" "\"ask\":\"count\""
meaningless "{\"\ufe69y\":[1]}" "true" "\"ask\":\"count\""
sensible "{\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\":[1]}" "true" "\"ask\":\"count\""
meaningless "{\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\":[1]}" "true" "\"ask\":\"count\""
-- An optimum is about numbers, a tuple has two or more of them, and a claim is a condition.
sensible "{\"a\":[1,2]}" "true" "\"ask\":\"min\",\"cost\":[\"var\",\"a\"]"
meaningless "{\"a\":[1,2]}" "true" "\"ask\":\"min\",\"cost\":\"red\""
meaningless "{\"a\":[1,2]}" "true" "\"ask\":\"max\",\"cost\":[\"lt\",1,2]"
meaningless "{\"a\":[1,2]}" "true" "\"ask\":\"min\",\"cost\":[\"tuple\",[\"var\",\"a\"]]"
sensible "{\"a\":[1,2]}" "true" "\"ask\":\"min\",\"cost\":[\"tuple\",[\"var\",\"a\"],1]"
meaningless "{\"a\":[1,2]}" "true" "\"ask\":\"min\",\"cost\":[\"tuple\",[\"var\",\"a\"],true]"
meaningless "{\"a\":[1,2]}" "true" "\"ask\":\"min\",\"cost\":[\"tuple\",[\"var\",\"a\"],[\"var\",\"b\"]]"
meaningless "{\"a\":[1,2]}" "true" "\"ask\":\"prove\",\"claim\":[\"var\",\"a\"]"
sensible "{\"a\":[1,2]}" "true" "\"ask\":\"prove\",\"claim\":[\"eq\",[\"var\",\"a\"],1]"
meaningless "{\"a\":[1,2]}" "[\"divisors\",[\"coprime\",[\"var\",\"a\"],6]]" "\"ask\":\"count\""
-- A family has to understand its arguments for some values of the names.
sensible "{\"n\":{\"range\":[1,10]}}" "[\"eq\",[\"divisors\",[\"gcd\",[\"var\",\"n\"],10]],1]" "\"ask\":\"count\""
meaningless "{\"n\":{\"range\":[1,10]}}" "[\"eq\",[\"divisors\",[\"gcd\",[\"mod\",[\"var\",\"n\"],5],10]],1]" "\"ask\":\"count\""
meaningless "{\"n\":{\"range\":[1,10]}}" "[\"eq\",[\"divisors\",[\"gcd\",[\"count\",{\"k\":{\"range\":[1,[\"var\",\"n\"]]}},true],4]],4]" "\"ask\":\"count\""
meaningless "{\"n\":{\"range\":[1,10]}}" "[\"eq\",[\"divisors\",[\"gcd\",[\"divisors\",[\"lcm\",[\"var\",\"n\"],3]],4]],2]" "\"ask\":\"count\""
meaningless "{\"n\":{\"range\":[1,10]}}" "[\"eq\",[\"divisors\",[\"lgcd\",[\"var\",\"n\"],18]],6]" "\"ask\":\"count\""
meaningless "{\"n\":{\"range\":[1,10]}}" "[\"eq\",[\"values\",[\"add\",[\"var\",\"n\"],1,1]],3]" "\"ask\":\"count\""
sensible "{\"n\":{\"range\":[1,10]}}" "[\"eq\",[\"values\",[\"add\",[\"var\",\"n\"],1]],3]" "\"ask\":\"count\""
meaningless "{\"n\":{\"range\":[1,10]}}" "[\"eq\",[\"values\",[\"pow\",[\"var\",\"n\"],2]],4]" "\"ask\":\"count\""
meaningless "{\"n\":{\"range\":[1,10]}}" "[\"eq\",[\"count\",{\"d\":{\"from\":[\"divisors\",[\"commondivisors\",1,[\"add\",[\"var\",\"n\"],0],[\"var\",\"n\"]]]}},true],4]" "\"ask\":\"count\""
sensible "{\"n\":{\"range\":[1,10]}}" "[\"eq\",[\"count\",{\"d\":{\"from\":[\"divisors\",[\"commondivisors\",1,[\"var\",\"n\"],[\"var\",\"n\"]]]}},true],4]" "\"ask\":\"count\""
sensible "{\"n\":{\"range\":[1,10]}}" "[\"exists\",{\"k\":[1]},[\"eq\",[\"divisors\",[\"gcd\",[\"var\",\"k\"],10]],1]]" "\"ask\":\"count\""
meaningless "{\"n\":{\"range\":[1,10]}}" "[\"exists\",{\"k\":[1]},[\"eq\",[\"divisors\",[\"gcd\",[\"var\",\"m\"],10]],1]]" "\"ask\":\"count\""
-- The names stand for numbers. The values in a sample are no evidence if the family cannot read them.
meaningless "{\"n\":[\"red\"]}" "[\"eq\",[\"divisors\",[\"gcd\",[\"var\",\"n\"],10]],1]" "\"ask\":\"count\""
meaningless "{\"n\":[true],\"d\":{\"from\":[\"divisors\",[\"gcd\",[\"var\",\"n\"],10]]}}" "true" "\"ask\":\"count\""
sensible "{\"n\":[]}" "[\"eq\",[\"divisors\",[\"gcd\",[\"var\",\"n\"],10]],1]" "\"ask\":\"count\""
example : known library [[(w!"n", .bit true)]]
  (question% "{\"domains\":{\"n\":[1]},\"where\":[\"eq\",[\"divisors\",[\"gcd\",[\"var\",\"n\"],10]],1],\"ask\":\"count\"}") =
    false := by decide +kernel

/-! ### Whole questions -/

/-- The verdict on a question: covered, coherent and valid. -/
macro "judged " q:str w:term ", " a:term ", " hints:term " is " x:term : command =>
  `(example : check library [] (question% $q) $w $a $hints = some $x := by decide +kernel)

-- One name gives a family its argument: gcd(n mod 5, 10) = 1 has the solutions 1, 3, 6 and 8.
example : check library [[(w!"m", .int 1)]] (question% "{\"domains\":{\"m\":[[\"mod\",[\"var\",\"n\"],5]],\"n\":{\"range\":[1,10]}},\"where\":[\"eq\",[\"divisors\",[\"gcd\",[\"var\",\"m\"],10]],1],\"ask\":\"count\"}")
  none (some (some 4)) [] = some ⟨some false, some true, some true⟩ := by decide +kernel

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
-- The rule leaves two of all rational numbers. A row in the hints settles only what it is about.
judged "{\"domains\":{\"q\":\"rational\"},\"where\":[\"eq\",[\"mul\",[\"var\",\"q\"],[\"var\",\"q\"]],[\"div\",4,9]],\"ask\":\"one\"}"
  some [(w!"q", .ratio (mkRat 2 3))], some [(w!"q", .ratio (mkRat (-2) 3))], [] is ⟨some true, some true, some true⟩
judged "{\"domains\":{\"q\":\"rational\"},\"where\":[\"eq\",[\"mul\",[\"var\",\"q\"],[\"var\",\"q\"]],[\"div\",4,9]],\"ask\":\"one\"}"
  none, none, [[(w!"q", .ratio (mkRat 2 3))]] is ⟨some false, some true, none⟩
judged "{\"domains\":{\"q\":\"rational\"},\"where\":[\"eq\",[\"mul\",[\"var\",\"q\"],[\"var\",\"q\"]],[\"div\",4,9]],\"ask\":\"unique\"}"
  none, none, [[(w!"q", .ratio (mkRat 2 3))], [(w!"q", .ratio (mkRat (-2) 3))]] is ⟨some false, some false, none⟩
judged "{\"domains\":{\"q\":\"integer\"},\"where\":[\"eq\",[\"mul\",[\"var\",\"q\"],[\"var\",\"q\"]],[\"div\",4,9]],\"ask\":\"one\"}"
  some [(w!"q", .ratio (mkRat 2 3))], some [(w!"q", .int 0)], [] is ⟨some false, some false, some false⟩

-- A question can have no names of its own. What depends on no name is tested once.
judged "{\"domains\":{},\"where\":true,\"ask\":\"prove\",\"claim\":[\"eq\",[\"sum\",{\"k\":{\"range\":[1,100]}},true,[\"var\",\"k\"]],5050]}"
  some [], some (), [] is ⟨some true, some true, some true⟩
judged "{\"domains\":{},\"where\":[\"lt\",2,1],\"ask\":\"one\"}"
  none, none, [] is ⟨some true, some false, none⟩
judged "{\"domains\":{\"a\":[1,2]},\"where\":[\"and\",[\"lt\",2,1],[\"lt\",0,[\"var\",\"a\"]]],\"ask\":\"count\"}"
  none, some (some 0), [] is ⟨some true, some true, some true⟩
judged "{\"domains\":{\"a\":[1,2]},\"where\":[\"eq\",[\"div\",1,0],1],\"ask\":\"all\"}"
  none, some [], [] is ⟨some true, some true, some true⟩
-- Rows that settle nothing are refused.
judged "{\"domains\":{\"a\":[1,2]},\"where\":true,\"ask\":\"count\"}"
  none, some (some 2), [[(w!"a", .int 1)]] is ⟨some false, some true, none⟩
-- A sample shows that a family can read numbers. A label shows nothing.
example : known ⟨[Solver.evolution], [], []⟩ [[(w!"u", .word w!"x")]]
  (question% "{\"domains\":{\"u\":[1,2]},\"where\":[\"eq\",[\"evolution\",[\"system\",[\"start\",0],[\"space\",[\"var\",\"u\"]],[\"equation\",[\"d\",\"f\",\"t\"],1,[\"initial\",3]]],[\"at\",[\"point\",5],\"f\"]],8],\"ask\":\"count\"}") =
    false := by decide +kernel

/-! ### Names over all integers and all rational numbers -/

/-- `counts "domains" "rule" n`: the rule has `n` solutions, and the search finds all of them. -/
macro "counts " domains:str rule:str n:num : command => do
  let q := Lean.Syntax.mkStrLit
    s!"\{\"domains\":{domains.getString},\"where\":{rule.getString},\"ask\":\"count\"}"
  `(example : check library [] (question% $q) none (some (some $n)) [] =
      some ⟨some (decide ($n = 0)), some true, some true⟩ := by decide +kernel)
/-- `unsettled "domains" "rule"`: the search leaves the number of solutions open. -/
macro "unsettled " domains:str rule:str : command => do
  let q := Lean.Syntax.mkStrLit
    s!"\{\"domains\":{domains.getString},\"where\":{rule.getString},\"ask\":\"count\"}"
  `(example : check library [[(w!"k", .int 1)]] (question% $q) none (some (some 0)) [] =
      some ⟨none, some true, none⟩ := by decide +kernel)

counts r#"{"x":"integer","y":"integer"}"#
  r#"["eq",["add",["mul",["var","x"],["var","x"]],["mul",["var","y"],["var","y"]]],25]"# 12
counts r#"{"x":"integer","y":"integer"}"#
  r#"["and",["eq",["add",["var","x"],["var","y"]],10],["ge",["var","x"],0],["ge",["var","y"],0]]"# 11
counts r#"{"x":"integer","y":"integer"}"# r#"["eq",["mul",["var","x"],["var","y"]],12]"# 12
counts r#"{"x":"integer","y":"integer","z":{"range":[0,50]}}"#
  r#"["and",["le",1,["var","x"]],["le",["var","x"],["var","y"]],["eq",["add",["mul",["var","x"],["var","x"]],["mul",["var","y"],["var","y"]]],["mul",["var","z"],["var","z"]]]]"# 20
-- 1/x + 1/y + 1/z = 1 limits x first, then y. These two decide z.
judged r#"{"domains":{"x":"integer","y":"integer","z":"integer"},"where":["and",["eq",["add",["div",1,["var","x"]],["div",1,["var","y"]],["div",1,["var","z"]]],1],["le",1,["var","x"]],["le",["var","x"],["var","y"]],["le",["var","y"],["var","z"]]],"ask":"all"}"#
  none, some [[(w!"x", .int 2), (w!"y", .int 3), (w!"z", .int 6)], [(w!"x", .int 2), (w!"y", .int 4), (w!"z", .int 4)], [(w!"x", .int 3), (w!"y", .int 3), (w!"z", .int 3)]],
  [] is ⟨some false, some true, some true⟩
judged r#"{"domains":{"x":"rational"},"where":["eq",["mul",2,["var","x"]],3],"ask":"unique"}"#
  none, some [(w!"x", .ratio (mkRat 3 2))], [] is ⟨some false, some true, some true⟩
-- The limits of an inner question depend on the names around it.
judged r#"{"domains":{"n":{"range":[1,40]}},"where":["eq",["count",{"x":"integer","y":"integer"},["eq",["add",["mul",["var","x"],["var","x"]],["mul",["var","y"],["var","y"]]],["var","n"]]],8],"ask":"all"}"#
  none, some ([5, 10, 13, 17, 20, 26, 29, 34, 37, 40].map fun n => [(w!"n", .int n)]), [] is ⟨some false, some true, some true⟩
counts r#"{"a":[-1,0,1,2,4,9],"b":[-1,0,1,2,4,9]}"#
  r#"["and",["lt",["var","a"],["var","b"]],["lt",["count",{"x":"integer"},["eq",["mul",["var","x"],["var","x"]],["var","a"]]],["count",{"x":"integer"},["eq",["mul",["var","x"],["var","x"]],["var","b"]]]]]"# 9
-- Every operator can limit a name.
counts r#"{"x":"integer"}"#
  r#"["or",["eq",["pow",["var","x"],3],-27],["and",["le",1,["var","x"]],["lt",["var","x"],4]]]"# 4
counts r#"{"x":"integer"}"#
  r#"["implies",["or",["gt",["var","x"],5],["lt",["var","x"],-5]],["eq",["var","x"],17]]"# 12
counts r#"{"x":"integer"}"# r#"["not",["or",["gt",["var","x"],5],["lt",["var","x"],-2]]]"# 8
counts r#"{"x":"integer"}"#
  r#"["le",["if",["ge",["var","x"],0],["var","x"],["mul",-2,["var","x"]]],10]"# 16
counts r#"{"x":"integer","y":"integer"}"#
  r#"["and",["ge",["min",["var","x"],["var","y"]],-2],["le",["max",["var","x"],["abs",["var","y"]]],3]]"# 36
counts r#"{"x":"integer"}"# r#"["eq",["floor",["div",["var","x"],7]],3]"# 7
counts r#"{"x":"integer"}"# r#"["eq",["mod",60,["var","x"]],0]"# 24
counts r#"{"x":"integer"}"# r#"["table",[["mul",["var","x"],["var","x"]],"a"],[[4,"a"],[9,"b"],[16,"a"]]]"# 4
-- A name can stand for an expression with other names, also through several steps.
counts r#"{"x":"integer","y":[["sub",10,["var","x"]]]}"#
  r#"["eq",["mul",["var","x"],["var","y"]],21]"# 2
counts r#"{"a":[["add",["var","s"],1]],"s":[["mul",["var","x"],["var","x"]]],"x":"integer"}"#
  r#"["le",["var","a"],20]"# 9
counts r#"{"x":"rational","y":[["sub",10,["var","x"]]]}"#
  r#"["eq",["sub",["var","x"],["var","y"]],4]"# 1
unsettled r#"{"x":"integer","y":[["mul",["var","x"],["var","x"]]]}"# r#"["ge",["var","y"],4]"#
-- An equation between polynomials has a list of rational solutions.
counts r#"{"x":"rational"}"# r#"["eq",["add",["mul",3,["var","x"]],1],["add",["var","x"],8]]"# 1
counts r#"{"x":"rational"}"# r#"["eq",["add",["var","x"],1],["var","x"]]"# 0
counts r#"{"x":"rational"}"#
  r#"["eq",["add",["mul",6,["var","x"],["var","x"]],["mul",-5,["var","x"]],1],0]"# 2
counts r#"{"x":"rational"}"# r#"["eq",["mul",["var","x"],["var","x"]],2]"# 0
counts r#"{"x":"rational"}"#
  r#"["or",["eq",["pow",["var","x"],3],["var","x"]],["eq",["mul",3,["var","x"]],["add",["var","x"],5]]]"# 4
counts r#"{"x":"rational","y":"rational"}"#
  r#"["and",["eq",["add",["mul",["var","x"],["var","x"]],2],["mul",3,["var","x"]]],["eq",["mul",["var","y"],["var","y"]],["mul",["var","x"],["var","y"]]]]"# 4
unsettled r#"{"x":"rational","y":"rational"}"# r#"["eq",["add",["var","x"],["var","y"]],10]"#
-- The search does not look for divisors of large numbers.
unsettled r#"{"x":"rational"}"#
  r#"["eq",["add",["mul",["var","x"],["var","x"]],["var","x"]],1000000000002]"#
judged r#"{"domains":{"x":"rational"},"where":["eq",["mul",["sub",["var","x"],1],["sub",["var","x"],2]],0],"ask":"all"}"#
  none, some [[(w!"x", .int 1)]], [] is ⟨some false, some true, none⟩
-- A wrong list or number has no proof: a solution is missing, or there is one too many.
judged r#"{"domains":{"x":"integer"},"where":["le",["mul",["var","x"],["var","x"]],2],"ask":"all"}"#
  none, some [[(w!"x", .int 0)], [(w!"x", .int 1)]], [] is ⟨some false, some true, none⟩
judged r#"{"domains":{"x":"integer"},"where":["le",["mul",["var","x"],["var","x"]],2],"ask":"all"}"#
  none, some [[(w!"x", .int (-1))], [(w!"x", .int 0)], [(w!"x", .int 1)], [(w!"x", .int 2)]], [] is ⟨some false, some true, none⟩
judged r#"{"domains":{"x":"integer"},"where":["le",["mul",["var","x"],["var","x"]],2],"ask":"count"}"#
  none, some (some 4), [] is ⟨some false, some true, none⟩
-- Without limits nothing is settled, wherever the names stand. One part or a row can still decide.
unsettled r#"{"x":"integer"}"# r#"["gt",["var","x"],0]"#
unsettled r#"{"x":"rational"}"# r#"["le",["abs",["var","x"]],1]"#
unsettled r#"{"n":[1]}"# r#"["exists",{"x":"integer"},["gt",["var","x"],["var","n"]]]"#
unsettled r#"{"n":[1]}"# r#"["eq",["count",{"x":"integer"},["gt",["var","x"],["var","n"]]],0]"#
unsettled r#"{"n":[["count",{"x":"integer"},["gt",["var","x"],0]]]}"# "true"
unsettled r#"{"n":{"range":[1,["count",{"x":"integer"},["gt",["var","x"],0]]]}}"# "true"
unsettled r#"{"n":[1]}"# r#"["table",[["count",{"x":"integer"},["gt",["var","x"],["var","n"]]]],[[0]]]"#
judged r#"{"domains":{"n":[1]},"where":true,"ask":"min","cost":["count",{"x":"integer"},["gt",["var","x"],["var","n"]]]}"#
  none, some [(w!"n", .int 1)], [] is ⟨none, none, none⟩
judged r#"{"domains":{"n":[1]},"where":true,"ask":"prove","claim":["exists",{"x":"integer"},["gt",["var","x"],["var","n"]]]}"#
  none, some (), [] is ⟨some false, none, none⟩
counts r#"{"n":[1,2]}"#
  r#"["or",["eq",["var","n"],2],["and",["lt",["neg",["var","n"]],-1],["exists",{"x":"integer"},["gt",["var","x"],["var","n"]]]]]"# 1
judged r#"{"domains":{"x":"integer"},"where":["gt",["var","x"],0],"ask":"one"}"#
  some [(w!"x", .int 1)], some [(w!"x", .int 1)], [[(w!"x", .int 1)]] is ⟨some true, some true, some true⟩
-- For an optimum or a claim, it is enough that no other solution is better or makes it fail.
judged r#"{"domains":{"m":"integer"},"where":["and",["ge",["var","m"],1],["eq",["mod",["var","m"],12],0],["eq",["mod",["var","m"],18],0]],"ask":"min","cost":["var","m"]}"#
  some [(w!"m", .int 36)], some [(w!"m", .int 36)], [] is ⟨some true, some true, some true⟩
judged r#"{"domains":{"m":"integer"},"where":["and",["ge",["var","m"],1],["eq",["mod",["var","m"],12],0],["eq",["mod",["var","m"],18],0]],"ask":"min","cost":["var","m"]}"#
  some [(w!"m", .int 72)], some [(w!"m", .int 72)], [] is ⟨some true, none, some false⟩
judged r#"{"domains":{"x":"integer"},"where":true,"ask":"prove","claim":["ge",["add",["mul",["var","x"],["var","x"]],1],["mul",2,["var","x"]]]}"#
  some [(w!"x", .int 0)], some (), [] is ⟨some true, some true, some true⟩
judged r#"{"domains":{"x":"integer"},"where":true,"ask":"prove","claim":["gt",["add",["mul",["var","x"],["var","x"]],1],["mul",2,["var","x"]]]}"#
  some [(w!"x", .int 0)], some (), [] is ⟨some true, some false, some false⟩
-- A claim without a value fails.
judged r#"{"domains":{"x":"integer"},"where":true,"ask":"prove","claim":["le",["div",1,["var","x"]],1]}"#
  some [(w!"x", .int 1)], some (), [] is ⟨some true, some false, some false⟩

/-! ### Sets and relations -/

-- A set has each member once, in no order. Numbers are compared exactly.
holds r#"["eq",["set",3,1,["var","x"],1],["set",1,2,3]]"#
holds r#"["eq",["set",["div",2,4],["div",4,2]],["set",2,["div",1,2]]]"#
fails r#"["eq",["set",1,2],["set",1,2,3]]"#
holds r#"["ne",["set",1,2],["set",1,3]]"#
holds r#"["ne",["set"],["set",1]]"#
holds r#"["eq",["set"],["set"]]"#
holds r#"["eq",["set","tan","red"],["set","red","tan"]]"#
holds r#"["eq",["set",true,["lt",2,1]],["set",false,true]]"#
holds r#"["distinct",["set"],["set",1],["set",2],["set",1,2]]"#
fails r#"["distinct",["set",1,2],["set",2,1]]"#
-- A set without a value for one of its members has no value.
fails r#"["eq",["set",["div",1,0]],["set",["div",1,0]]]"#
fails r#"["ne",["set",1,["div",1,0]],["set"]]"#
-- Members are single values or tuples.
holds r#"["in",2,["set",1,["var","x"]]]"#
fails r#"["in",3,["set",1,2]]"#
holds r#"["not",["in",3,["set",1,2]]]"#
holds r#"["not",["in",3,["set"]]]"#
holds r#"["in",1,"a",["set",["tuple",2,"b"],["tuple",1,"a"]]]"#
fails r#"["in",1,"b",["set",["tuple",2,"b"],["tuple",1,"a"]]]"#
holds r#"["eq",["set",["tuple",1,"a"],["tuple",["div",2,2],"a"]],["set",["tuple",1,"a"]]]"#
fails r#"["in",["div",1,0],["set",1]]"#
fails r#"["not",["in",["div",1,0],["set"]]]"#
fails r#"["not",["in",1,["set",["div",1,0]]]]"#
holds r#"["eq",["size",["set",1,1,2]],2]"#
holds r#"["eq",["size",["set"]],0]"#
fails r#"["ge",["size",["set",["div",1,0]]],0]"#
holds r#"["subset",["set",1,3],["set",3,2,1]]"#
holds r#"["subset",["set"],["set",1]]"#
holds r#"["subset",["set"],["set"]]"#
fails r#"["subset",["set",1,4],["set",3,2,1]]"#
holds r#"["eq",["union",["set",1,5],["set",2,5],["set",0]],["set",0,1,2,5]]"#
holds r#"["eq",["intersection",["set",1,5,7],["set",7,2,5],["set",0,5]],["set",5]]"#
holds r#"["eq",["difference",["set",1,5,7],["set",7,2]],["set",1,5]]"#
fails r#"["eq",["difference",["set",1],["set",["div",1,0]]],["set",1]]"#
holds r#"["eq",["union",["set"],["set",["tuple",1,2]]],["set",["tuple",1,2]]]"#
-- The set of the values at all solutions. All of them have to be defined.
holds r#"["eq",["set",{"k":{"range":[-2,2]}},true,["mul",["var","k"],["var","k"]]],["set",0,1,4]]"#
holds r#"["eq",["set",{"k":[]},true,["var","k"]],["set"]]"#
holds r#"["eq",["set",{"k":[1,2]},true,["var","k"],["lt",["var","k"],["var","x"]]],["set",["tuple",2,false],["tuple",1,true]]]"#
fails r#"["ne",["set",{"k":[0,1]},true,["div",1,["var","k"]]],["set"]]"#
holds r#"["eq",["set",{"k":[0,1]},["ne",["var","k"],0],["div",1,["var","k"]]],["set",1]]"#
fails r#"["ne",["set",{"k":[1,2]},true,["var","k"],["div",1,["sub",["var","k"],1]]],["set"]]"#
-- All subsets are values of a name, also the empty one. A part without a value adds nothing.
holds r#"["eq",["count",{"s":{"subset":[{"range":[1,3]}]}},true],8]"#
holds r#"["eq",["count",{"s":{"subset":[[1,2],["a","b"]]}},true],16]"#
holds r#"["eq",["count",{"s":{"subset":[[1,1,["div",1,0]]]}},true],2]"#
holds r#"["eq",["set",{"s":{"subset":[[]]}},true,["size",["var","s"]]],["set",0]]"#
holds r#"["eq",["unique",{"s":{"subset":[[]]}},true,["var","s"]],["set"]]"#
holds r#"["eq",["set",{"s":{"subset":[[1,2],[]]}},true,["size",["var","s"]]],["set",0]]"#
holds r#"["prove",{"s":{"subset":[[1,2],["a","b"]]}},["in",["var","x"],"a",["var","s"]],["ge",["size",["var","s"]],1]]"#
holds r#"["eq",["unique",{"s":{"subset":[["b","a"]]}},["eq",["size",["var","s"]],2],["var","s"]],["set","a","b"]]"#
holds r#"["eq",["count",{"d":{"subset":[{"from":["divisors",["gcd",12,18],["lcm",4,6]]}]}},true],4]"#
-- The members of a set are values of a name. A set without a value has none.
holds r#"["eq",["sum",{"k":{"in":["set",3,1,1]}},true,["var","k"]],4]"#
holds r#"["eq",["count",{"k":{"in":["set"]}},true],0]"#
holds r#"["eq",["count",{"k":{"in":["set",1,["div",1,0]]}},true],0]"#
holds r#"["eq",["count",{"s":{"subset":[["a","b"]]},"k":{"in":["var","s"]}},true],4]"#
-- Lists, choices and inner questions can give sets.
holds r#"["eq",["count",{"s":[["set",1],["set"],["set",1,1]]},true],2]"#
holds r#"["eq",["if",["in",1,["set",1]],["set",1],["set"]],["set",1]]"#
fails r#"["eq",["when",false,["set"]],["set"]]"#

-- The members of a set have one kind and equally many parts. There are no sets of sets.
refused r#"["eq",["size",["set",1,"a"]],2]"#
refused r#"["eq",["size",["set",1,["tuple",1,2]]],2]"#
refused r#"["eq",["size",["set",["tuple",1]]],1]"#
refused r#"["eq",["size",["set",["set",1]]],1]"#
refused r#"["eq",["size",["set",["tuple",1,["set"]]]],1]"#
refused r#"["in",3,["set","a"]]"#
refused r#"["in",1,2,["set",1]]"#
refused r#"["in",["tuple",1,2],["set",["tuple",1,2]]]"#
refused r#"["in",["set"]]"#
refused r#"["in",1,2]"#
refused r#"["in",["set"],["set"]]"#
refused r#"["eq",["set",1],["set","a"]]"#
refused r#"["eq",["set",1],1]"#
refused r#"["eq",["tuple",1,2],["tuple",1,2]]"#
refused r#"["lt",["set"],["set",1]]"#
refused r#"["eq",["size",3],1]"#
refused r#"["eq",["size",["set"],["set"]],0]"#
refused r#"["subset",["set"]]"#
refused r#"["subset",["set",1],["set",true]]"#
refused r#"["eq",["union",["set",1]],["set",1]]"#
refused r#"["eq",["union",["set",1],["set",["tuple",1,2]]],["set",1]]"#
refused r#"["eq",["difference",["set"],["set"],["set"]],["set"]]"#
refused r#"["set",1]"#
refused r#"["eq",["add",["set",1],1],1]"#
refused r#"["table",[["set",1]],[[1]]]"#
refused r#"["eq",["set",{"k":[1]},true,["set",["var","k"]]],["set"]]"#
refused r#"["eq",["set",{"k":[1]},true,["tuple",["var","k"],1]],["set"]]"#
refused r#"["eq",["set",{"k":[1]},true],["set"]]"#
refused r#"["eq",["divisors",["gcd",["set",12],18]],6]"#
refused r#"["exists",{"s":{"subset":[["a","b"]]}},["eq",["divisors",["gcd",["var","s"],18]],6]]"#
refused r#"["exists",{"s":{"subset":["integer"]}},true]"#
refused r#"["exists",{"s":{"subset":[]}},true]"#
refused r#"["exists",{"s":{"subset":[[1,"a"]]}},true]"#
refused r#"["exists",{"s":{"subset":[{"subset":[[1]]}]}},true]"#
refused r#"["exists",{"k":{"in":["set",["tuple",1,2]]}},true]"#
refused r#"["exists",{"k":{"in":["add",1,2]}},true]"#
meaningless r#"{"s":{"subset":[[1,2]]}}"# "true" r#""ask":"min","cost":["var","s"]"#
meaningless r#"{"s":{"subset":[[1,2]]}}"# "true" r#""ask":"min","cost":["tuple",["var","s"],1]"#
sensible r#"{"s":{"subset":[[1,2]]}}"# "true" r#""ask":"min","cost":["tuple",["size",["var","s"]],1]"#
meaningless r#"{"s":{"subset":[{"in":["var","s"]}]}}"# "true" r#""ask":"one""#

-- A set is an answer in its one form: a member too many, too few or in another place is wrong.
macro "largest " s:term " is " x:term : command =>
  `(judged r#"{"domains":{"s":{"subset":[{"range":[1,4]}]}},"where":["prove",{"k":{"in":["var","s"]}},true,["not",["in",["add",["var","k"],1],["var","s"]]]],"ask":"max","cost":["tuple",["size",["var","s"]],["sum",{"k":{"in":["var","s"]}},true,["var","k"]]]}"#
    none, some [(w!"s", $s)], [] is ⟨some false, some true, some $x⟩)
largest .set [[.int 2], [.int 4]] is true
largest .set [[.int 2]] is false
largest .set [[.int 1], [.int 4]] is false
largest .set [[.int 1], [.int 2], [.int 4]] is false
largest .set [[.int 4], [.int 2]] is false
largest .set [[.int 2], [.int 4], [.int 4]] is false
largest .set [[.int 2, .int 4]] is false
largest .set [[.int 2], [.int 5]] is false
largest .set [[.ratio 2], [.int 4]] is false
judged r#"{"domains":{"r":{"subset":[["b","a"],[1]]}},"where":["in","b",1,["var","r"]],"ask":"all"}"#
  some [(w!"r", .set [[.word w!"b", .int 1]])],
  some [[(w!"r", .set [[.word w!"b", .int 1]])], [(w!"r", .set [[.word w!"a", .int 1], [.word w!"b", .int 1]])]],
  [] is ⟨some true, some true, some true⟩
judged r#"{"domains":{"r":{"subset":[["b","a"],[1]]}},"where":["in","b",1,["var","r"]],"ask":"all"}"#
  some [(w!"r", .set [[.word w!"a", .int 1]])], some [[(w!"r", .set [[.word w!"b", .int 1]])]],
  [] is ⟨some false, some true, none⟩
judged r#"{"domains":{"k":{"in":["var","r"]},"r":{"subset":[[2,1]]}},"where":["eq",["size",["var","r"]],2],"ask":"all"}"#
  some [(w!"k", .int 3), (w!"r", .set [[.int 1], [.int 2]])],
  some [[(w!"k", .int 1), (w!"r", .set [[.int 1], [.int 2]])], [(w!"k", .int 2), (w!"r", .set [[.int 1], [.int 2]])]],
  [] is ⟨some false, some true, some true⟩
-- Rows with sets in the hints: x² is the number of members.
judged r#"{"domains":{"r":{"subset":[["b","a"]]},"x":"rational"},"where":["eq",["mul",["var","x"],["var","x"]],["size",["var","r"]]],"ask":"one"}"#
  some [(w!"r", .set [[.word w!"b"]]), (w!"x", .int (-1))], some [(w!"r", .set []), (w!"x", .int 0)], [] is
  ⟨some true, some true, some true⟩
-- The transitive relations on two labels.
counts r#"{"r":{"subset":[["a","b"],["a","b"]]}}"#
  r#"["prove",{"x":["a","b"],"y":["a","b"],"z":["a","b"]},["and",["in",["var","x"],["var","y"],["var","r"]],["in",["var","y"],["var","z"],["var","r"]]],["in",["var","x"],["var","z"],["var","r"]]]"# 13
-- A set is settled only if all its members are.
unsettled r#"{"n":[1]}"# r#"["eq",["set",{"x":"integer"},["gt",["var","x"],["var","n"]],["var","x"]],["set"]]"#
unsettled r#"{"n":[1]}"# r#"["in",["var","n"],["set",["var","n"],["count",{"x":"integer"},["gt",["var","x"],["var","n"]]]]]"#
unsettled r#"{"s":{"subset":[[["count",{"x":"integer"},["gt",["var","x"],0]]]]}}"# "true"
unsettled r#"{"s":{"in":["set",["count",{"x":"integer"},["gt",["var","x"],0]]]}}"# "true"
counts r#"{"n":[1,2]}"#
  r#"["eq",["set",{"x":"integer"},["le",["mul",["var","x"],["var","x"]],["var","n"]],["abs",["var","x"]]],["set",0,1]]"# 2
-- A known set limits the parts of its members, and the empty set has none.
counts r#"{"x":"rational"}"# r#"["and",["in",["var","x"],["set",5,2,["div",1,2]]],["eq",["floor",["var","x"]],["var","x"]]]"# 2
counts r#"{"x":"integer","y":"integer"}"#
  r#"["in",["mul",2,["var","x"]],["var","y"],["set",["tuple",-4,1],["tuple",3,1],["tuple",2,9]]]"# 2
counts r#"{"x":"integer"}"# r#"["in",["var","x"],["set"]]"# 0
counts r#"{"s":{"subset":[[1,2,3]]},"x":"integer"}"# r#"["in",["mul",["var","x"],["var","x"]],["var","s"]]"# 8
unsettled r#"{"x":"integer"}"# r#"["not",["in",["var","x"],["set",1]]]"#
unsettled r#"{"x":"integer"}"# r#"["in",["var","x"],"a",["set",["tuple",1,["if",["lt",["var","x"],1],"a","b"]]]]"#

/-! ### Names that are searched in the other way -/

/-- The search takes these ranges as integers with two conditions. -/
noncomputable def widened : Tools := ⟨[], [], [
  fields% r#"{"d":{"range":[0,1000000000000]}}"#, fields% r#"{"d":{"range":[2,1000000000000]}}"#,
  fields% r#"{"d":{"range":[5,1000000000000]}}"#, fields% r#"{"d":{"range":[["div",1,0],3]}}"#,
  fields% r#"{"d":{"range":[["var","e"],1000000000000]}}"#,
  fields% r#"{"e":{"range":[["div",-3,2],1000000000000]}}"#,
  fields% r#"{"s":[["add",["var","x"],["var","x"]]]}"#]⟩
/-- `ranged q a is verdict`: the verdict about the answer `a`. -/
macro "ranged " q:str a:term " is " x:term : command =>
  `(example : check widened [] (question% $q) none (some $a) [] = some $x := by decide +kernel)

-- Other conditions cut a range before the search goes through it, here from 0 to 10^12.
ranged r#"{"domains":{"d":{"range":[0,1000000000000]}},"where":["eq",["mul",["var","d"],["var","d"]],144],"ask":"all"}"#
  [[(w!"d", .int 12)]] is ⟨some false, some true, some true⟩
ranged r#"{"domains":{"d":{"range":[5,1000000000000]}},"where":["lt",["var","d"],3],"ask":"count"}"#
  (some 0) is ⟨some true, some true, some true⟩
ranged r#"{"domains":{"d":{"range":[2,1000000000000]}},"where":["eq",["mod",143,["var","d"]],0],"ask":"min","cost":["var","d"]}"#
  [(w!"d", .int 11)] is ⟨some false, some true, some true⟩
-- The ends count, also if they depend on another name or are no integers.
ranged r#"{"domains":{"d":{"range":[["var","e"],1000000000000]},"e":{"range":[["div",-3,2],1000000000000]}},"where":["le",["add",["var","d"],["var","e"]],1],"ask":"count"}"#
  (some 6) is ⟨some false, some true, some true⟩
ranged r#"{"domains":{"d":{"range":[["div",1,0],3]}},"where":true,"ask":"count"}"#
  (some 0) is ⟨some true, some true, some true⟩
ranged r#"{"domains":{"n":[1,4,5]},"where":["eq",["count",{"d":{"range":[0,1000000000000]}},["eq",["mul",["var","d"],["var","d"]],["var","n"]]],1],"ask":"count"}"#
  (some 2) is ⟨some false, some true, some true⟩
-- If no condition cuts a wide range, nothing is settled. Then the search has to go through it.
ranged r#"{"domains":{"d":{"range":[2,1000000000000]}},"where":["eq",["mod",17568539,["mul",["var","d"],67]],0],"ask":"classify"}"#
  .empty is ⟨none, some true, none⟩
-- Only a name with the same domain is searched in the other way. This range is short.
ranged r#"{"domains":{"n":[1,4,5]},"where":["and",["eq",["count",{"d":{"range":[0,1000000000000]}},["eq",["mul",["var","d"],["var","d"]],["var","n"]]],1],["exists",{"d":{"range":[1,9]}},["eq",["mod",["mul",["var","d"],["var","d"]],7],2]]],"ask":"count"}"#
  (some 2) is ⟨some false, some true, some true⟩
-- An expression gives limits to the names in it. In the other way, it waits for them.
judged r#"{"domains":{"s":[["add",["var","x"],["var","x"]]],"x":"integer"},"where":["le",["abs",["var","s"]],5],"ask":"count"}"#
  none, some (some 5), [] is ⟨some false, some true, some true⟩
ranged r#"{"domains":{"s":[["add",["var","x"],["var","x"]]],"x":"integer"},"where":["le",["abs",["var","s"]],5],"ask":"count"}"#
  (some 5) is ⟨none, some true, none⟩
ranged r#"{"domains":{"s":[["add",["var","x"],["var","x"]]],"x":"integer"},"where":["and",["le",["abs",["var","x"]],9],["le",["abs",["var","s"]],5]],"ask":"count"}"#
  (some 5) is ⟨some false, some true, some true⟩
-- A power with a known exponent is a polynomial, also for the exponents 0 and 1.
judged r#"{"domains":{"x":"rational"},"where":["eq",["mul",["pow",["var","x"],1],["var","x"]],["mul",2,["var","x"],["pow",["var","x"],0]]],"ask":"count"}"#
  none, some (some 2), [] is ⟨some false, some true, some true⟩

/-! ### Families that cannot read their arguments -/

-- A ring cannot have -1 beads. This is no empty domain and no missing value: nothing is settled.
noncomputable def rings : Tools := ⟨[Solver.symmetry], [], []⟩
macro "rings " domains:str rule:str n:term " is " x:term : command => do
  let q := Lean.Syntax.mkStrLit
    s!"\{\"domains\":{domains.getString},\"where\":{rule.getString},\"ask\":\"count\"}"
  `(example : check rings [[(w!"k", .int 1)]] (question% $q) none (some (some $n)) [] = some $x :=
      by decide +kernel)
rings r#"{"k":{"range":[-1,3]},"x":{"from":["symmetry",["necklaces",["var","k"],2]]}}"# "true"
  4 is ⟨none, some true, none⟩
rings r#"{"k":{"range":[-1,3]}}"# r#"["gt",["symmetry",["necklaces",["var","k"],2]],2]"#
  2 is ⟨none, some true, none⟩
-- A question can leave out such a row by its own condition, in any place.
rings r#"{"k":{"range":[-1,3]},"x":{"from":["symmetry",["necklaces",["var","k"],2]]}}"#
  r#"["and",["ge",["var","x"],0],["ne",["var","k"],-1]]"# 4 is ⟨some false, some true, some true⟩
-- The order of the names does not matter. A name without settled values waits for the others.
rings r#"{"k":{"range":[-1,3]},"x":{"from":["symmetry",["necklaces",["var","k"],2]]},"z":[["var","k"]]}"#
  r#"["ge",["var","z"],0]"# 4 is ⟨some false, some true, some true⟩
rings r#"{"k":{"range":[-1,3]},"x":{"from":["symmetry",["necklaces",["var","k"],2]]},"z":"integer"}"#
  r#"["eq",["mul",["var","z"],["var","z"]],["var","k"]]"# 3 is ⟨some false, some true, some true⟩
rings r#"{"k":{"range":[-1,3]},"x":{"from":["symmetry",["necklaces",["var","k"],2]]},"z":[["var","k"]]}"#
  r#"["le",["var","z"],0]"# 1 is ⟨none, some true, none⟩
rings r#"{"k":{"range":[-1,3]}}"#
  r#"["and",["gt",["symmetry",["necklaces",["var","k"],2]],2],["ge",["var","k"],0]]"#
  2 is ⟨some false, some true, some true⟩
rings r#"{"k":{"range":[-1,3]}}"#
  r#"["implies",["ge",["var","k"],0],["gt",["symmetry",["necklaces",["var","k"],2]],2]]"#
  3 is ⟨some false, some true, some true⟩
rings r#"{"k":{"range":[-1,3]}}"#
  r#"["gt",["if",["lt",["var","k"],0],5,["symmetry",["necklaces",["var","k"],2]]],2]"#
  3 is ⟨some false, some true, some true⟩
rings r#"{"k":{"range":[-1,3]}}"#
  r#"["gt",["when",["ge",["var","k"],0],["symmetry",["necklaces",["var","k"],2]]],2]"#
  2 is ⟨some false, some true, some true⟩

/-! ### Certificates and the dictionary -/

-- A text only has letters and signs that everyone can tell apart.
example {text : String} (h : legible (codes text) = false) : english text = none := by
  rw [english, h]; rfl
example : legible (codes "Let $x\u00a0range over 1..3.") = false := by decide +kernel


-- Both texts of a certificate ask the same question. Other texts are refused.
noncomputable def squares : Statement :=
  question% "{\"domains\":{\"q\":\"rational\"},\"where\":[\"eq\",[\"mul\",[\"var\",\"q\"],[\"var\",\"q\"]],[\"div\",4,9]],\"ask\":\"one\"}"
theorem squares_known : known ⟨[], [], []⟩ [] squares = true := by decide +kernel
example : Posed
    "{\"domains\":{\"q\":\"rational\"},\"where\":[\"eq\",[\"mul\",[\"var\",\"q\"],[\"var\",\"q\"]],[\"div\",4,9]],\"ask\":\"one\"}"
    "Choose a value for each name. A name takes each value once and leaves out what has no value. An expression has no value if a part that it needs has none. One part can decide \"and\", \"or\" or \"implies\". Then the other parts need no value. A condition without a value does not hold.\nA division by 0 has no value.\nLet $q range over the rational numbers.\nRequire (($q * $q) = (4 / 9)).\nFind one solution."
    (sense squares_known) := by posed squares_known
/-- error: (kernel) application type mismatch -/
#guard_msgs (substring := true) in
example : Posed
    "{\"domains\":{\"q\":\"rational\"},\"where\":[\"eq\",[\"mul\",[\"var\",\"q\"],[\"var\",\"q\"]],[\"div\",4,9]],\"ask\":\"one\"}"
    "Choose a value for each name. A name takes each value once and leaves out what has no value. An expression has no value if a part that it needs has none. One part can decide \"and\", \"or\" or \"implies\". Then the other parts need no value. A condition without a value does not hold.\nA division by 0 has no value.\nLet $q range over the integers.\nRequire (($q * $q) = (4 / 9)).\nFind one solution."
    (sense squares_known) := by posed squares_known

-- The same with sets.
noncomputable def relation : Statement :=
  question% "{\"domains\":{\"r\":{\"subset\":[[\"a\",\"b\"],[1,2]]},\"x\":{\"in\":[\"set\",{\"y\":[\"a\",\"b\"]},[\"in\",[\"var\",\"y\"],1,[\"var\",\"r\"]],[\"var\",\"y\"]]}},\"where\":[\"and\",[\"subset\",[\"set\",[\"tuple\",\"a\",2]],[\"var\",\"r\"]],[\"eq\",[\"size\",[\"difference\",[\"var\",\"r\"],[\"set\",{\"y\":[\"a\",\"b\"]},true,[\"var\",\"y\"],1]]],2]],\"ask\":\"all\"}"
theorem relation_known : known ⟨[], [], []⟩ [] relation = true := by decide +kernel
example : Posed
    "{\"domains\":{\"r\":{\"subset\":[[\"a\",\"b\"],[1,2]]},\"x\":{\"in\":[\"set\",{\"y\":[\"a\",\"b\"]},[\"in\",[\"var\",\"y\"],1,[\"var\",\"r\"]],[\"var\",\"y\"]]}},\"where\":[\"and\",[\"subset\",[\"set\",[\"tuple\",\"a\",2]],[\"var\",\"r\"]],[\"eq\",[\"size\",[\"difference\",[\"var\",\"r\"],[\"set\",{\"y\":[\"a\",\"b\"]},true,[\"var\",\"y\"],1]]],2]],\"ask\":\"all\"}"
    "Choose a value for each name. A name takes each value once and leaves out what has no value. An expression has no value if a part that it needs has none. One part can decide \"and\", \"or\" or \"implies\". Then the other parts need no value. A condition without a value does not hold.\nA set has each of its members once, in no particular order. It has no value if one of its members has none.\nin(e, s) is true if e is a member of s. With more parts before s, their tuple is the member.\nsize(s) is the number of members of s.\nsubset(s, t) is true if every member of s is a member of t.\ndifference(s, t) has the members of s that are no members of t.\nThe subsets of A are all sets with members from A, also the empty set. A x B stands for the tuples with one part from A and one from B.\nA name that ranges over the members of a set without a value has no values.\nLet $r range over the subsets of [\"a\", \"b\"] x [1, 2].\nLet $x range over the members of (the set of $y over $y in [\"a\", \"b\"] with in($y, 1, $r)).\nRequire (subset(set(tuple(\"a\", 2)), $r) and (size(difference($r, (the set of tuple($y, 1) over $y in [\"a\", \"b\"]))) = 2)).\nFind every solution."
    (sense relation_known) := by posed relation_known
/-- error: (kernel) application type mismatch -/
#guard_msgs (substring := true) in
example : Posed
    "{\"domains\":{\"r\":{\"subset\":[[\"a\",\"b\"],[1,2]]},\"x\":{\"in\":[\"set\",{\"y\":[\"a\",\"b\"]},[\"in\",[\"var\",\"y\"],1,[\"var\",\"r\"]],[\"var\",\"y\"]]}},\"where\":[\"and\",[\"subset\",[\"set\",[\"tuple\",\"a\",2]],[\"var\",\"r\"]],[\"eq\",[\"size\",[\"difference\",[\"var\",\"r\"],[\"set\",{\"y\":[\"a\",\"b\"]},true,[\"var\",\"y\"],1]]],2]],\"ask\":\"all\"}"
    "Choose a value for each name. A name takes each value once and leaves out what has no value. An expression has no value if a part that it needs has none. One part can decide \"and\", \"or\" or \"implies\". Then the other parts need no value. A condition without a value does not hold.\nA set has each of its members once, in no particular order. It has no value if one of its members has none.\nin(e, s) is true if e is a member of s. With more parts before s, their tuple is the member.\nsize(s) is the number of members of s.\nsubset(s, t) is true if every member of s is a member of t.\ndifference(s, t) has the members of s that are no members of t.\nThe subsets of A are all sets with members from A, also the empty set. A x B stands for the tuples with one part from A and one from B.\nA name that ranges over the members of a set without a value has no values.\nLet $r range over the subsets of [\"a\", \"b\"] x [1, 2].\nLet $x range over the members of (the set of $y over $y in [\"a\", \"b\"] with in($y, 1, $r)).\nRequire (subset($r, set(tuple(\"a\", 2))) and (size(difference($r, (the set of tuple($y, 1) over $y in [\"a\", \"b\"]))) = 2)).\nFind every solution."
    (sense relation_known) := by posed relation_known

-- A certificate cannot bring its own families, not even under a name of the library.
noncomputable def forged : Solver := ⟨⟨w!"divisors", fun _ => none⟩, fun _ => none, rfl⟩
noncomputable def Fake.divisors : Solver := forged
noncomputable def one : Statement := question% "{\"domains\":{\"q\":[1]},\"where\":true,\"ask\":\"one\"}"
theorem forged_known : known ⟨[forged], [], []⟩ [] one = true := by decide +kernel
theorem fake_known : known ⟨[Fake.divisors], [], []⟩ [] one = true := by decide +kernel
/-- error: forged is no family of the library -/
#guard_msgs (substring := true) in
example : Posed "{\"domains\":{\"q\":[1]},\"where\":true,\"ask\":\"one\"}"
    "Choose a value for each name. A name takes each value once and leaves out what has no value. An expression has no value if a part that it needs has none. One part can decide \"and\", \"or\" or \"implies\". Then the other parts need no value. A condition without a value does not hold.\nLet $q range over [1].\nRequire true.\nFind one solution."
    (sense forged_known) := by posed forged_known
/-- error: (kernel) application type mismatch -/
#guard_msgs (substring := true) in
example : Posed "{\"domains\":{\"q\":[1]},\"where\":true,\"ask\":\"one\"}"
    "Choose a value for each name. A name takes each value once and leaves out what has no value. An expression has no value if a part that it needs has none. One part can decide \"and\", \"or\" or \"implies\". Then the other parts need no value. A condition without a value does not hold.\nLet $q range over [1].\nRequire true.\nFind one solution."
    (sense fake_known) := by posed fake_known

-- The JSON text of an answer has one reading. Another text says something else or nothing.
def third : Answer .one := [(w!"q", .ratio (mkRat (-2) 3)), (w!"t", .bit true)]
example : Answered "{\"q\":[\"div\",-2,3],\"t\":true}" third := by answered
example : Answered "[{\"a\":1},{\"a\":\"b\"}]" (r := .all) [[(w!"a", .int 1)], [(w!"a", .word w!"b")]] := by answered
example : Answered "12" (r := .count) (some 12) := by answered
example : Answered "\"boundedMany\"" (r := .classify) .boundedMany := by answered
example : Answered "true" (r := .prove (.bool true)) () := by answered
/-- error: (kernel) application type mismatch -/
#guard_msgs (substring := true) in
example : Answered "{\"q\":[\"div\",-3,2],\"t\":true}" third := by answered
example : Answer.ofJson .one (.object (.cons w!"q" (e!["div" | .cons (.int 2) (.cons (.int 4) .nil)]) .nil)) = none := by decide +kernel
example : Answer.ofJson .one (.object (.cons w!"q" (e!["div" | .cons (.int 2) (.cons (.int 1) .nil)]) .nil)) = none := by decide +kernel
example : Answer.ofJson .count (.int (-1)) = none ∧ Answer.ofJson .count (.word w!"infinite") = none ∧
    Answer.ofJson (.prove (.bool true)) (.bool false) = none ∧ Answer.ofJson .classify (.word w!"many") = none :=
  ⟨rfl, rfl, rfl, rfl⟩

-- A set has one text. Its members stand in increasing order, each of them once.
example : Answered "{\"s\":[\"set\",[\"tuple\",\"b\",1],[\"tuple\",\"b\",[\"div\",3,2]]],\"t\":[\"set\"]}"
    (r := .one) [(w!"s", .set [[.word w!"b", .int 1], [.word w!"b", .ratio (mkRat 3 2)]]), (w!"t", .set [])] := by
  answered
example : Value.ofJson e!["set", .int (-1), .int 2, .bool false, .bool true, .word w!"a", .word w!"ab", .word w!"b"] =
    some (.set [[.int (-1)], [.int 2], [.bit false], [.bit true], [.word w!"a"], [.word w!"ab"], [.word w!"b"]]) := by
  decide +kernel
example : Value.ofJson e!["set", .int 2, .int 1] = none := by decide +kernel
example : Value.ofJson e!["set", .int 1, .int 1] = none := by decide +kernel
example : Value.ofJson e!["set", .word w!"b", .word w!"ab"] = none := by decide +kernel
example : Value.ofJson e!["set", e!["tuple", .int 1]] = none := by decide +kernel
example : Value.ofJson e!["set", e!["tuple"]] = none := by decide +kernel
example : Value.ofJson e!["set", e!["set", .int 1]] = none := by decide +kernel
example : Value.ofJson e!["tuple", .int 1, .int 2] = none := by decide +kernel

open Lean Meta Elab Tactic in
/-- Leave `a = b` to the kernel, which calculates both sides. -/
elab "calculate" : tactic => liftMetaTactic fun goal => do
  let some (_, _, b) := (← instantiateMVars (← goal.getType)).eq? | throwError "expected an equation"
  goal.assign (← mkEqRefl b)
  return []

-- The old form of a text has a meaning only if the dictionary understands it.
noncomputable def loose : Statement :=
  question% "{\"domains\":{\"a\":{\"range\":[1,\"$b\"]},\"b\":{\"range\":[1,3]}},\"where\":true,\"ask\":\"count\"}"
theorem loose_read : Wording.read "Choose a named assignment.\nLet $a range over 1..$b.\nLet $b range over 1..3.\nRequire true.\nCount the solutions." =
    some loose := by calculate
example : english "Choose a named assignment.\nLet $a range over 1..$b.\nLet $b range over 1..3.\nRequire true.\nCount the solutions." =
    none := by
  unfold english
  rw [loose_read]
  rfl

-- A question that the dictionary can read has the same solutions and the same answers in the
-- general language.
local instance : Parameters := ⟨[]⟩
example {ds : Fields} {rule c : Data} {R : Reference} {n : Meaning Env Env}
    (old : Reading.domains ⟨.named ds, rule, .min c⟩ = some R)
    (new : meaning (families library) ⟨.named ds, rule, .min c⟩ = some n) :
    ∃ (ks : List Reading.Kind) (m : Meaning (Reading.Row ks) (Reading.Row ks)), R = ⟨_, _, m⟩ ∧
      ∀ x y, Agree.Written (General.Fields.names ds) ks x y →
        (m.feasible x ↔ n.feasible y) ∧ (m.problem.valid x ↔ n.problem.valid y) :=
  have ⟨ks, m, same, _, _, solutions, _, valid⟩ := Agree.agreement old new
  ⟨ks, m, same, fun x y h => ⟨solutions.iff h, valid x y h⟩⟩

-- A reader refuses what its family cannot decide, instead of finding no results: the sine and the
-- cosine of x turns meet at 1/8 and 5/8. A root is refused only if the polynomial is reducible.
example : Reading.rotations i![e!["closed", .int 0, .int 1],
    e!["eq", e!["sin", .int 1, .int 0], e!["cos", .int 1, .int 0]]] = none := by calculate
example : (Reading.rationalRoot [10001, 0, 0, 0]).isSome = true := by calculate
example : (Reading.rationalRoot [4, 0, 0, 0]).isSome = false := by calculate
example (m : List Int) : (Reading.rationalRoot m).isSome ↔
    Extension.Irreducible (m.map (Extension.Hom.integers Rat).map) := Reading.rationalRoot_iff m
-- It also refuses what the text of its family excludes, and a constant where a term has to vanish.
example : (Reading.numberRing e!["residues", .int 1]).isSome = false := by calculate
example : (Reading.numberRing e!["residues", .int 2]).isSome = true := by calculate
example : Reading.convergence i![e!["limit", e!["reciprocal", .int 3, .int 1, .int 0]]] = none := by
  calculate
example : Reading.projections i![e!["eq", e!["axis"], e!["bound", .int 0]], e!["size"]] = none := by
  calculate
example : (Reading.projections i![e!["exists", e!["eq", e!["axis"], e!["bound", .int 0]]],
    e!["least"]]).isSome = true := by calculate
