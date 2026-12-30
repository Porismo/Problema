import Problema.Reading
import Problema.LinearSystem
import Problema.Subspace
import Problema.Spectrum
import Problema.Factors
import Problema.PolynomialRoot
import Problema.Matrix
import Problema.FieldSystem
import Problema.RingPolynomial
import Problema.Polynomial
import Problema.Equation
import Problema.PolySystem
import Problema.Radical
import Problema.Group
import Problema.Ring
import Problema.Field
import Problema.Symmetry
import Problema.TrigIdentity
import Problema.Divisors
import Problema.Nonlinear
import Problema.Summation
import Problema.Recurrence
import Problema.Generating
import Problema.CountingSieve
import Problema.Walks
/-!
The dictionary for algebra. Each family has one entry, named after the word
that starts its rules, and one reader for the words of its questions.
-/

noncomputable section
namespace Problema.Reading
variable [Parameters]

/-! ### Linear systems -/

def linsolveQuery (n : Nat) : Data → Option LinearSystem.Query
  | e!["rank"] => some .rank
  | e!["nullity"] => some .nullity
  | e!["consistent"] => some .consistent
  | e!["determined"] => some .determined
  | e!["isfree", i] => do some (.isFree (← below n i))
  | e!["solution", i] => do some (.solution (← below n i))
  | e!["particular", i] => do some (.particular (← below n i))
  | e!["specified", i, v] => do some (.specified (← below n i) (← numbers n w!"values" v))
  | e!["kernel", j, i] => do some (.kernel (← below n j) (← below n i))
  | _ => none

/-- Each equation lists its right-hand side and one coefficient for each unknown. -/
def linsolve : Items → Option Values
  | i![n, e!["equations" | rows] | qs] => do
    let n ← nat n
    some (LinearSystem.reading n (← each (numbers (n + 1) w!"equation") rows)
      (← each (linsolveQuery n) qs))
  | _ => none

/-! ### Subspaces -/

def subspacesQuery (n m : Nat) : Data → Option (Subspace.Query n)
  | e!["dimension"] => some .dimension
  | e!["independent"] => some .independent
  | e!["basis", k, i] => do some (.basis (← below m k) (← place n i))
  | e!["contains", v] => do some (.contains (← numbers n w!"vector" v))
  | e!["perpendicular", v] => do some (.perpendicular (← numbers n w!"vector" v))
  | e!["distancesq", v] => do some (.distancesq (← numbers n w!"vector" v))
  | e!["project", v, i] => do some (.project (← numbers n w!"vector" v) (← place n i))
  | e!["residual", v, i] => do some (.residual (← numbers n w!"vector" v) (← place n i))
  | _ => none

def subspaces : Items → Option Values
  | i![e!["span", n | vs] | qs] => do
    let n ← nat n
    let vs ← each (numbers n w!"vector") vs
    some (Subspace.reading n vs (← each (subspacesQuery n vs.length) qs))
  | _ => none

/-! ### Spectra of matrices with two rows -/

def spectrumQuery : Data → Option Spectrum.Query
  | e!["eigenvalues"] => some .eigenvalues
  | e!["eigenpair", t, x, y] => do
    some (.eigenpair (← fraction t) (← fraction x) (← fraction y))
  | e!["eigenvector", t, i] => do some (.eigenvector (← fraction t) (← place 2 i))
  | e!["diagonalizable"] => some .diagonalizable
  | e!["diagonal", i] => do some (.diagonal (← place 2 i))
  | e!["basis", i, j] => do some (.basis (← place 2 i) (← place 2 j))
  | e!["projector", t, i, j] => do
    some (.projector (← fraction t) (← place 2 i) (← place 2 j))
  | _ => none

def spectrum : Items → Option Values
  | i![e!["matrix", a, b] | qs] => do
    some (Spectrum.reading [← numbers 2 w!"row" a, ← numbers 2 w!"row" b]
      (← each spectrumQuery qs))
  | _ => none

/-! ### Factors and roots of a polynomial -/

def factorsQuery : Data → Option Factors.Query
  | e!["quotient", d, i] => do some (.quotient (← column w!"values" d) (← nat i))
  | e!["remainder", d, i] => do some (.remainder (← column w!"values" d) (← nat i))
  | e!["divisible", d] => do some (.divisible (← column w!"values" d))
  | e!["residue", x] => do some (.residue (← fraction x))
  | e!["multiplicity", x] => do some (.multiplicity (← fraction x))
  | e!["reconstruct" | ds] => do some (.reconstruct (← each (column w!"values") ds))
  | _ => none

def factors : Items → Option Values
  | i![p | qs] => do some (Factors.reading (← column w!"values" p) (← each factorsQuery qs))
  | _ => none

def polyrootsQuery : Data → Option PolynomialRoot.Query
  | e!["rational", p] => do some (.rational, ← column w!"values" p)
  | e!["integral", p] => do some (.integral, ← column w!"values" p)
  | e!["infinite", p] => do some (.infinite, ← column w!"values" p)
  | _ => none

def polyroots (qs : Items) : Option Values := do
  some (PolynomialRoot.reading (← each polyrootsQuery qs))

/-! ### Matrices -/

/-- A matrix with its numbers of rows and columns. -/
structure Shaped where
  rows : Nat
  columns : Nat
  value : Matrix.Expr rows columns

/-- Combine two matrices of the same shape. -/
def Shaped.join (f : {m n : Nat} → Matrix.Expr m n → Matrix.Expr m n → Matrix.Expr m n)
    (a b : Shaped) : Option Shaped :=
  if h : b.rows = a.rows ∧ b.columns = a.columns then
    some ⟨a.rows, a.columns, f a.value (h.1 ▸ h.2 ▸ b.value)⟩
  else none

def Shaped.mul (a b : Shaped) : Option Shaped :=
  if h : b.rows = a.columns then some ⟨a.rows, b.columns, .mul a.value (h ▸ b.value)⟩ else none

/-- A square matrix. -/
def Shaped.square (a : Shaped) : Option ((n : Nat) × Matrix.Expr n n) :=
  if h : a.columns = a.rows then some ⟨a.rows, h ▸ a.value⟩ else none

def matrix : Data → Option Shaped
  | e!["matrix" | rows] => do
    let rows ← each (column w!"row") rows
    let first ← rows.head?
    if rows.all (·.length = first.length) then
      some ⟨rows.length, first.length, .literal rows.length first.length rows⟩ else none
  | e!["identity", n] => do let n ← nat n; some ⟨n, n, .unit n⟩
  | e!["scale", c, a] => do
    let a ← matrix a; some ⟨a.rows, a.columns, .scale (← fraction c) a.value⟩
  | e!["transpose", a] => do let a ← matrix a; some ⟨a.columns, a.rows, .transpose a.value⟩
  | e!["inverse", a] => do
    let ⟨n, a⟩ ← (← matrix a).square; some ⟨n, n, .inverse a⟩
  | e!["power", a, k] => do
    let ⟨n, a⟩ ← (← matrix a).square; some ⟨n, n, .power a (← nat k)⟩
  | e!["add", a, b] => do (← matrix a).join .add (← matrix b)
  | e!["sub", a, b] => do (← matrix a).join .sub (← matrix b)
  | e!["mul", a, b] => do (← matrix a).mul (← matrix b)
  | _ => none
termination_by structural d => d

def matricesQuery : Data → Option Matrix.Query
  | e!["entries", a] => do some (.entries (← matrix a).value)
  | e!["entry", a, i, j] => do
    let a ← matrix a; some (.entry a.value (← place a.rows i) (← place a.columns j))
  | e!["trace", a] => do let ⟨_, a⟩ ← (← matrix a).square; some (.trace a)
  | e!["determinant", a] => do let ⟨_, a⟩ ← (← matrix a).square; some (.determinant a)
  | _ => none

def matrices (qs : Items) : Option Values := do
  some (Matrix.reading (← each matricesQuery qs))

/-! ### Polynomials in d variables -/

/-- One exponent for each variable. -/
def exponents (d : Nat) (ks : Items) : Option (Polynomial.Key d) := do
  let ks ← each nat ks
  if h : ks.length = d then some ⟨ks, h⟩ else none

def polynomialExpr (d : Nat) : Data → Option (Option (Polynomial.Expr d))
  | e!["monomial" | ks] => do some (some (.monomial (← exponents d ks)))
  | e!["mul", a, b] => do
    let a ← polynomialExpr d a; let b ← polynomialExpr d b
    some (a.bind fun u => b.map fun v => .mul u v)
  | e!["sub", a, b] => do
    let a ← polynomialExpr d a; let b ← polynomialExpr d b
    some (a.bind fun u => b.map fun v => .sub u v)
  | e!["add", a, b] => do
    let a ← polynomialExpr d a; let b ← polynomialExpr d b
    some (a.bind fun u => b.map fun v => .add u v)
  | e!["pow", a, k] => do
    let a ← polynomialExpr d a; let k ← nat k
    some (a.map fun u => .pow u k)
  | e!["neg", a] => do
    let a ← polynomialExpr d a
    some (a.map fun u => .mul (.const (-1)) u)
  | x => (fraction x).map fun c => c.map .const
termination_by structural x => x

def polynomialQuery (d : Nat) : Data → Option (Polynomial.Query d)
  | e!["evaluate" | xs] => do some (.evaluate (← exactly d (← each fraction xs)))
  | e!["identity", q] => do some (.identity (← polynomialExpr d q))
  | e!["coefficient" | ks] => do some (.coefficient (← exponents d ks))
  | e!["coefficients"] => some .coefficients
  | _ => none

def polynomial : Items → Option Values
  | i![d, p | qs] => do
    let d ← nat d
    some (Polynomial.reading d (← polynomialExpr d p) (← each (polynomialQuery d) qs))
  | _ => none

/-! ### Equations between quotients of polynomials -/

def quotients (l r : Data) : Option (Equation.Equality (Option Rat)) :=
  match l, r with
  | e!["over", a, b], e!["over", c, d] => do
    some ⟨← column w!"values" a, ← column w!"values" b,
      ← column w!"values" c, ← column w!"values" d⟩
  | _, _ => none

def equationsQuery : Data → Option Equation.Query
  | e!["rational", l, r] => do some (.rational, ← quotients l r)
  | e!["integral", l, r] => do some (.integral, ← quotients l r)
  | e!["infinite", l, r] => do some (.infinite, ← quotients l r)
  | _ => none

def equations (qs : Items) : Option Values := do
  some (Equation.reading (← each equationsQuery qs))

/-! ### Triangular polynomial systems -/

/-- One term: a coefficient and the exponents of the earlier variables. -/
def sparseTerm (n : Nat) : Data → Option (Option Rat × List Nat)
  | e!["term", c | ks] => do some (← fraction c, ← exactly n (← each nat ks))
  | _ => none

/-- A polynomial in n coordinates. -/
def sparse (n : Nat) : Data → Option PolySystem.Sparse
  | e!["sparse" | ts] => each (sparseTerm n) ts
  | c => do some [(← fraction c, [])]

/-- One polynomial for each new coordinate. Its coefficients use the n coordinates before it. -/
def monic (n : Nat) : Items → Option (List (List PolySystem.Sparse))
  | .nil => some []
  | .cons e!["monic" | cs] rows => do
    let row ← each (sparse n) cs
    some (row :: (← monic (n + 1) rows))
  | _ => none

def polysys : Items → Option Values
  | i![e!["triangular" | rows], e!["zeros" | zs], target] => do
    let rows ← monic 0 rows
    let n := rows.length
    some (PolySystem.reading
      (PolySystem.input rows (← each (sparse n) zs) (← sparse n target)))
  | _ => none

/-! ### Numbers with one square root -/

def radical : Data → Option Radical.Expr
  | e!["surd", x, y] => do some (.surd (← fraction x) (← fraction y))
  | e!["add", a, b] => do some (.add (← radical a) (← radical b))
  | e!["sub", a, b] => do some (.sub (← radical a) (← radical b))
  | e!["mul", a, b] => do some (.mul (← radical a) (← radical b))
  | e!["conjugate", a] => do some (.conjugate (← radical a))
  | e!["power", a, k] => do some (.power (← radical a) (← nat k))
  | _ => none
termination_by structural d => d

def radicalsQuery : Data → Option Radical.Query
  | e!["sign", a] => do some (.sign (← radical a))
  | e!["compare", a, b] => do some (.compare (← radical a) (← radical b))
  | e!["value", a] => do some (.value (← radical a))
  | e!["constant", a] => do some (.constant (← radical a))
  | e!["coefficient", a] => do some (.coefficient (← radical a))
  | e!["trace", a] => do some (.trace (← radical a))
  | e!["norm", a] => do some (.norm (← radical a))
  | _ => none

def radicals : Items → Option Values
  | i![d | qs] => do some (Radical.reading (← fraction d) (← each radicalsQuery qs))
  | _ => none

/-! ### Finite groups, rings and fields, given by their tables -/

/-- A multiplication table and its size. -/
def cayley : Data → Option ((n : Nat) × Group.Op n)
  | e!["cayley" | rows] => do some ⟨rows.length, ← square rows.length rows⟩
  | _ => none

def morphism (n : Nat) (r : Group.Request) (t f : Data) : Option (Group.Query n) := do
  let ⟨m, t⟩ ← cayley t
  some (.morphism r m t (Group.mapping (← numbers n w!"map" f)))

def finitegroupsQuery (n : Nat) : Data → Option (Group.Query n)
  | e!["isgroup"] => some .isgroup
  | e!["identity"] => some .unit
  | e!["abelian"] => some .abelian
  | e!["center"] => some .center
  | e!["generated", a] => do some (.generated (Group.elements (← column w!"elements" a)))
  | e!["generatedsize", a] => do some (.generatedsize (Group.elements (← column w!"elements" a)))
  | e!["subgroup", a] => do some (.subgroup (Group.elements (← column w!"elements" a)))
  | e!["image", t, f] => morphism n .image t f
  | e!["kernel", t, f] => morphism n .kernel t f
  | e!["homomorphism", t, f] => morphism n .homomorphism t f
  | _ => none

def finitegroups : Items → Option Values
  | i![g | qs] => do
    let ⟨n, g⟩ ← cayley g
    some (Group.reading n g (← each (finitegroupsQuery n) qs))
  | _ => none

def ringExpr : Data → Option Ring.Expr
  | e!["indeterminate"] => some .indeterminate
  | e!["label", q] => do some (.label (← fraction q))
  | e!["plus", a, b] => do some (.plus (← ringExpr a) (← ringExpr b))
  | e!["times", a, b] => do some (.times (← ringExpr a) (← ringExpr b))
  | _ => none
termination_by structural d => d

def ringsQuery : Data → Option Ring.Query
  | e!["isring"] => some .isRing
  | e!["ideal"] => some .ideal
  | e!["order"] => some .order
  | e!["units"] => some .units
  | e!["coset", x] => do some (.coset (← fraction x))
  | e!["roots", p, q] => do some (.roots (← ringExpr p) (← ringExpr q))
  | _ => none

def rings : Items → Option Values
  | i![e!["ring", z, o, e!["addition" | add], e!["multiplication" | mul]], s | qs] => do
    let n := add.length
    let ids ← labels n w!"subset" s
    let member ← entries (n := n) ((List.range n).map fun k => decide (k ∈ ids))
    some (Ring.reading n ⟨← place n z, ← place n o, ← square n add, ← square n mul⟩ member
      (← each ringsQuery qs))
  | _ => none

/-- Addition or multiplication in a field with n elements, one row after the other. -/
def cells (n tag : Nat) (t : Data) : Option (Fin n → Fin n → Fin n) := do
  let xs ← places n tag t
  if xs.length = n * n then entries (← (split n xs).mapM fun r => entries r) else none

/-- A field, its size and its tables. The elements 0 and 1 are zero and one. -/
def field : Data → Option ((n : Nat) × Field.Table n)
  | e!["field", n, plus, times] => do
    let n ← nat n
    if h : 1 < n then
      some ⟨n, ⟨0, by omega⟩, ⟨1, h⟩, ← cells n w!"plus" plus, ← cells n w!"times" times⟩
    else none
  | _ => none

def fieldExpr (n : Nat) : Data → Option (Field.Expr n)
  | e!["fadd", a, b] => do some (.apply .add (← fieldExpr n a) (← fieldExpr n b))
  | e!["fsub", a, b] => do some (.apply .sub (← fieldExpr n a) (← fieldExpr n b))
  | e!["fmul", a, b] => do some (.apply .mul (← fieldExpr n a) (← fieldExpr n b))
  | e!["fdiv", a, b] => do some (.apply .div (← fieldExpr n a) (← fieldExpr n b))
  | e!["lift", g, u, a] => do
    let ⟨m, g⟩ ← field g
    some (.lift m g (← entries (← places n w!"map" u)) (← fieldExpr m a))
  | x => do some (.label (← fraction x))
termination_by structural x => x

def extensionsQuery (n : Nat) : Data → Option (Field.Query n)
  | e!["value", a] => do some (.value (← fieldExpr n a))
  | e!["isfield"] => some .field
  | e!["embedding", g, u] => do
    let ⟨m, g⟩ ← field g
    some (.embedding m g (← entries (← places n w!"map" u)))
  | e!["subfield", s] => do
    let ids ← labels n w!"points" s
    some (.subfield fun x => decide (x.val ∈ ids))
  | _ => none

def extensions : Items → Option Values
  | i![f | qs] => do
    let ⟨n, f⟩ ← field f
    some (Field.reading n f (← each (extensionsQuery n) qs))
  | _ => none

/-! ### Colorings of a ring up to symmetry -/

def symmetryQuery : Data → Option Symmetry.Query
  | e!["necklaces", n, k] => do some (.ring .necklaces (← nat n) (← fraction k))
  | e!["bracelets", n, k] => do some (.ring .bracelets (← nat n) (← fraction k))
  | e!["add", a, b] => do some (.add (← symmetryQuery a) (← symmetryQuery b))
  | e!["mul", a, b] => do some (.mul (← symmetryQuery a) (← symmetryQuery b))
  | _ => none
termination_by structural d => d

def symmetry (qs : Items) : Option Values := do
  some (Symmetry.reading (← each symmetryQuery qs))

/-! ### Trigonometric polynomials in n angles -/

/-- One integer multiple for each angle. -/
def frequencies (n : Nat) (ks : Items) : Option (TrigIdentity.Key n) := do
  let ks ← each int ks
  if h : ks.length = n then some ⟨ks, h⟩ else none

def trigpolyExpr (n : Nat) : Data → Option (Option (TrigIdentity.Expr n))
  | e!["cos" | ks] => do some (some (.cos (← frequencies n ks)))
  | e!["sin" | ks] => do some (some (.sin (← frequencies n ks)))
  | e!["mul", a, b] => do
    let a ← trigpolyExpr n a; let b ← trigpolyExpr n b
    some (a.bind fun u => b.map fun v => .mul u v)
  | e!["add", a, b] => do
    let a ← trigpolyExpr n a; let b ← trigpolyExpr n b
    some (a.bind fun u => b.map fun v => .add u v)
  | e!["sub", a, b] => do
    let a ← trigpolyExpr n a; let b ← trigpolyExpr n b
    some (a.bind fun u => b.map fun v => .sub u v)
  | e!["neg", a] => do
    let a ← trigpolyExpr n a
    some (a.map .neg)
  | e!["pow", a, k] => do
    let a ← trigpolyExpr n a; let k ← nat k
    some (a.map fun u => .pow u k)
  | x => (fraction x).map fun c => c.map .const
termination_by structural x => x

def trigpolyQuery (n : Nat) : Data → Option (TrigIdentity.Query n)
  | e!["evaluate" | cs] => do
    some (.evaluate (← exactly n (← each (numbers 2 w!"circle") cs)))
  | e!["identity", q] => do some (.identity (← trigpolyExpr n q))
  | e!["offset", q] => do some (.offset (← trigpolyExpr n q))
  | _ => none

def trigpoly : Items → Option Values
  | i![n, p | qs] => do
    let n ← nat n
    some (TrigIdentity.reading n (← trigpolyExpr n p) (← each (trigpolyQuery n) qs))
  | _ => none

/-! ### Divisibility -/

def divisorsExpr : Data → Option Divisors.Expr
  | e!["gcd", a, b] => do some (.binary .gcd (← divisorsExpr a) (← divisorsExpr b))
  | e!["lcm", a, b] => do some (.binary .lcm (← divisorsExpr a) (← divisorsExpr b))
  | e!["divides", a, b] => do some (.binary .divides (← divisorsExpr a) (← divisorsExpr b))
  | e!["coprime", a, b] => do some (.binary .coprime (← divisorsExpr a) (← divisorsExpr b))
  | e!["exactdiv", a, b] => do some (.binary .exactdiv (← divisorsExpr a) (← divisorsExpr b))
  | x => do some (.scalar (← fraction x))
termination_by structural x => x

def divisorsQuery : Data → Option Divisors.Query
  | e!["commondivisors", a, n | xs] => do
    some (.within .divisor (← divisorsExpr a) (← nat n) (← each divisorsExpr xs))
  | e!["commonmultiples", a, n | xs] => do
    some (.within .multiple (← divisorsExpr a) (← nat n) (← each divisorsExpr xs))
  | x => do some (.value (← divisorsExpr x))

def divisors (qs : Items) : Option Values := do
  some (Divisors.reading (← each divisorsQuery qs))

/-! ### Conics cut by lines -/

def level : Data → Option Values
  | e!["line", a, b] => each fraction i![a, b]
  | e!["split", a, b, c] => each fraction i![a, b, c]
  | _ => none

def nonlinearQuery : Data → Option Nonlinear.Query
  | e!["pairs"] => some .pairs
  | e!["infinite"] => some .infinite
  | e!["contains", x, y] => do some (.contains (← fraction x) (← fraction y))
  | e!["project", a, b, c] => do
    some (.project (← fraction a) (← fraction b) (← fraction c))
  | _ => none

def nonlinear : Items → Option Values
  | i![l, e!["equations" | rows] | qs] => do
    some (Nonlinear.reading (← level l) (← each (numbers 6 w!"conic") rows)
      (← each nonlinearQuery qs))
  | _ => none

/-! ### Finite sums -/

def sequence : Data → Option (Option Summation.Series)
  | e!["powers", x, d, p] => do
    some (Summation.grid (← fraction x) (← fraction d) (some 1) (← column w!"values" p))
  | e!["geometric", q, x, d, p] => do
    some (Summation.grid (← fraction x) (← fraction d) (← fraction q) (← column w!"values" p))
  | e!["delta", s] => do some (Summation.delta (← sequence s))
  | e!["add", a, b] => do some (Summation.add (← sequence a) (← sequence b))
  | e!["sub", a, b] => do some (Summation.sub (← sequence a) (← sequence b))
  | _ => none
termination_by structural d => d

def summationQuery : Data → Option Summation.Query
  | e!["sum", n, s] => do some (← nat n, ← sequence s)
  | _ => none

def summation (qs : Items) : Option Values := do
  some (Summation.reading (← each summationQuery qs))

/-! ### Linear recurrences -/

/-- A constant and one coefficient for each of d coordinates. -/
def affineRow (d : Nat) : Data → Option Values := numbers (d + 1) w!"affine"

def recurrenceQuery (d : Nat) : Data → Option Recurrence.Query
  | e!["at", t, r] => do some (← nat t, ← affineRow d r)
  | _ => none

def recurrence : Items → Option Values
  | i![start, e!["step" | rows] | qs] => do
    let start ← column w!"initial" start
    let d := start.length
    some (Recurrence.reading start (← exactly d (← each (affineRow d) rows))
      (← each (recurrenceQuery d) qs))
  | _ => none

/-! ### Power series -/

def series : Data → Option Generating.Expr
  | e!["series" | cs] => do some (.series (← each fraction cs))
  | e!["pow", a, k] => do some (.pow (← series a) (← nat k))
  | e!["add", a, b] => do some (.combine (fun x y => x + y) (← series a) (← series b))
  | e!["sub", a, b] => do some (.combine (fun x y => x - y) (← series a) (← series b))
  | e!["mul", a, b] => do some (.mul (← series a) (← series b))
  | e!["div", a, b] => do some (.div (← series a) (← series b))
  | _ => none
termination_by structural d => d

def generating : Items → Option Values
  | i![f, e!["coefficients" | is]] => do
    some (Generating.reading (← series f) (← each nat is))
  | _ => none

/-! ### Words and injections that hit a number of groups -/

def countingQuery : Data → Option Counting.Query
  | e!["words", n, t] => do some ⟨.words, ← nat n, ← fraction t⟩
  | e!["injections", n, t] => do some ⟨.injections, ← nat n, ← fraction t⟩
  | _ => none

def counting : Items → Option Values
  | i![m, e!["groups" | gs] | qs] => do
    some (Counting.reading (← fraction m) (← each (column w!"labels") gs)
      (← each countingQuery qs))
  | _ => none

/-! ### Walks in a graph -/

/-- A move from one node to another, and its cost. -/
def walksMove : Data → Option (Walks.Move (Option Rat))
  | e!["move", a, b, c] => do some ⟨← int a, ← int b, ← fraction c⟩
  | _ => none

def walksQuery : Data → Option Walks.Query
  | e!["count"] => some .count
  | e!["least"] => some .least
  | e!["greatest"] => some .greatest
  | e!["cheapest"] => some .cheapest
  | e!["dearest"] => some .dearest
  | e!["cost", r] => do some (.cost (← int r))
  | e!["step", r, i] => do some (.step (← int r) (← int i))
  | _ => none

/-- After the moves and the end nodes come the start and the number of moves of a walk. -/
def walks : Items → Option Values
  | i![e!["moves" | ms], e!["ends" | es], s, k | qs] => do
    some (Walks.reading (← each walksMove ms) (← each int es) (← int s) (← int k)
      (← each walksQuery qs))
  | _ => none

/-! ### Number fields and commutative rings

The Rust printer proves primality and irreducibility in the reference. Here the
same facts are decided, so a field or ring is read only if it is one. Over the
rationals the evidence is found the way Rust finds it; any evidence that the
kernel accepts gives the same field, since proofs are not compared. Where Rust
finds no points, Kronecker's search at the first points still decides, so that
only a reducible polynomial is refused. -/

/-- The integers modulo a prime. -/
def primeField (p : Nat) : Option Number.Field :=
  if h : Prime.test p = true then some (Number.modulo p (Prime.of_test h)) else none

/-- The primes that Rust tries before Kronecker's search. -/
def smallPrimes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

/-- The first prime q with q^e at most 250 and no monic factor of degree e modulo q. -/
def moduloEvidence (m : List Int) (e : Nat) : List Nat → Option Extension.Evidence
  | [] => none
  | q :: qs =>
    if 250 < q ^ e then none
    else if (Extension.Evidence.modulo q).refutes m e then some (.modulo q)
    else moduloEvidence m e qs

/-- The positive divisors d of n with d * d at most n, from `d` on, counted with their
cofactors. -/
def divisorPairs (n : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, d =>
    if n < d * d then 0
    else (if n % d = 0 then (if d * d = n then 1 else 2) else 0) + divisorPairs n fuel (d + 1)

/-- Rust's points 0, -1, 1, -2, 2, … -/
def kroneckerPoint (k : Nat) : Int :=
  if k % 2 = 0 then ((k / 2 : Nat) : Int) else -(((k + 1) / 2 : Nat) : Int)

/-- Points with small values, with the number of divisors of their values. A
zero value means a rational root. -/
def kroneckerPoints (m : List Int) : List Nat → Option (List (Nat × Int))
  | [] => some []
  | k :: ks => do
    let rest ← kroneckerPoints m ks
    let t := kroneckerPoint k
    let v := Extension.value (m ++ [1]) t
    if v = 0 then none
    else if v.natAbs ≤ 10000 then some ((divisorPairs v.natAbs (v.natAbs + 1) 1, t) :: rest)
    else some rest

/-- Insert a point by its number of divisors, then by its value. -/
def insertPoint (p : Nat × Int) : List (Nat × Int) → List (Nat × Int)
  | [] => [p]
  | q :: qs =>
    if p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2) then p :: q :: qs else q :: insertPoint p qs

/-- Kronecker's search at the e points with the fewest divisors, or at the first e points
if fewer than e have small values. -/
def kroneckerEvidence (m : List Int) (e : Nat) : Option Extension.Evidence := do
  let ps ← kroneckerPoints m (List.range 40)
  let ts := ((ps.foldr insertPoint []).take e).map (·.2)
  if ts.length = e then some (.values ts)
  else some (.values ((List.range e).map kroneckerPoint))

/-- Evidence that no monic factor has degree e. -/
def evidenceAt (m : List Int) (e : Nat) : Option Extension.Evidence :=
  match moduloEvidence m e smallPrimes with
  | some ev => some ev
  | none => kroneckerEvidence m e

/-- Evidence for each degree from 1 to half the degree. -/
def evidence (m : List Int) : List Nat → Option (List Extension.Evidence)
  | [] => some []
  | e :: es => do some ((← evidenceAt m e) :: (← evidence m es))

/-- The rationals with a root of x^d + m[d-1] x^(d-1) + … + m[0] adjoined. -/
def rationalRoot (m : List Int) : Option Number.Field :=
  (evidence m ((List.range (m.length / 2)).map (· + 1))).bind fun ev =>
    if h : Extension.certify m ev = true then
      some (Number.adjoin Number.rationals (m.map (Extension.Hom.integers Rat).map)
        (Extension.certify_sound m ev h))
    else none

section
omit [Parameters]

private theorem moduloEvidence_refutes {m : List Int} {e : Nat} {qs : List Nat}
    {ev : Extension.Evidence} (h : moduloEvidence m e qs = some ev) : ev.refutes m e = true := by
  induction qs with
  | nil => contradiction
  | cons q qs ih =>
    rw [moduloEvidence] at h
    split at h
    · contradiction
    · split at h
      · rename_i found
        cases h
        exact found
      · exact ih h

private theorem points_distinct (n : Nat) : ((List.range n).map kroneckerPoint).Nodup := by
  refine List.pairwise_map.mpr (List.nodup_range.imp fun {a b} ne h => ne ?_)
  simp only [kroneckerPoint] at h
  split at h <;> split at h <;> omega

/-- Without an integer root the search finds points, each of them once. -/
private theorem kroneckerPoints_some {m : List Int}
    (h : ∀ t, Extension.value (m ++ [1]) t ≠ 0) (ks : List Nat) :
    ∃ ps, kroneckerPoints m ks = some ps ∧
      (ps.map (·.2)).Sublist (ks.map kroneckerPoint) := by
  induction ks with
  | nil => exact ⟨[], rfl, .slnil⟩
  | cons k ks ih =>
    obtain ⟨ps, eq, sub⟩ := ih
    simp only [kroneckerPoints, eq, Option.bind_eq_bind, Option.bind_some, h, ↓reduceIte]
    split
    · exact ⟨_, rfl, sub.cons_cons _⟩
    · exact ⟨_, rfl, sub.cons _⟩

private theorem insertPoint_perm (p : Nat × Int) (ps : List (Nat × Int)) :
    (insertPoint p ps).Perm (p :: ps) := by
  induction ps with
  | nil => exact .refl _
  | cons q ps ih =>
    rw [insertPoint]
    split
    · exact .refl _
    · exact (ih.cons q).trans (.swap p q ps)

private theorem sorted_perm (ps : List (Nat × Int)) : (ps.foldr insertPoint []).Perm ps := by
  induction ps with
  | nil => exact .refl _
  | cons p ps ih => exact (insertPoint_perm p _).trans (ih.cons p)

/-- The evidence for an irreducible polynomial is found and holds. -/
private theorem evidenceAt_some {m : List Int}
    (h : Extension.Irreducible (m.map (Extension.Hom.integers Rat).map)) {e : Nat}
    (pos : 0 < e) (half : e ≤ m.length / 2) :
    ∃ ev, evidenceAt m e = some ev ∧ ev.refutes m e = true := by
  unfold evidenceAt
  cases found : moduloEvidence m e smallPrimes with
  | some ev => exact ⟨ev, rfl, moduloEvidence_refutes found⟩
  | none =>
    obtain ⟨ps, eq, sub⟩ := kroneckerPoints_some (Extension.no_root h (by omega)) (List.range 40)
    simp only [kroneckerEvidence, eq, Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i len
      refine ⟨_, rfl, Extension.kronecker_complete h pos half ?_ len⟩
      exact ((List.take_sublist e _).map _).nodup
        (((sorted_perm ps).map (·.2)).nodup_iff.mpr (sub.nodup (points_distinct 40)))
    · exact ⟨_, rfl, Extension.kronecker_complete h pos half (points_distinct e) (by simp)⟩

private theorem evidence_some {m : List Int}
    (h : Extension.Irreducible (m.map (Extension.Hom.integers Rat).map)) (es : List Nat)
    (range : ∀ e ∈ es, 0 < e ∧ e ≤ m.length / 2) :
    ∃ evs, evidence m es = some evs ∧ evs.length = es.length ∧
      ∀ i (hi : i < es.length), (evs.getD i (.modulo 0)).refutes m es[i] = true := by
  induction es with
  | nil => exact ⟨[], rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | cons e es ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp range
    obtain ⟨ev, eq, good⟩ := evidenceAt_some h first.1 first.2
    obtain ⟨evs, eqs, len, all⟩ := ih rest
    refine ⟨ev :: evs, by simp [evidence, eq, eqs], by simp [len], ?_⟩
    rintro (_ | i) hi
    · exact good
    · exact all i (by simpa using hi)

/-- A root is adjoined exactly if the polynomial is irreducible, so a refusal shows that it
is not. -/
theorem rationalRoot_iff (m : List Int) :
    (rationalRoot m).isSome ↔
      Extension.Irreducible (m.map (Extension.Hom.integers Rat).map) := by
  constructor
  · intro h
    cases eq : evidence m ((List.range (m.length / 2)).map (· + 1)) with
    | none => simp [rationalRoot, eq] at h
    | some ev =>
      by_cases c : Extension.certify m ev = true
      · exact Extension.certify_sound m ev c
      · simp [rationalRoot, eq, c] at h
  · intro h
    obtain ⟨ev, eq, len, all⟩ := evidence_some h ((List.range (m.length / 2)).map (· + 1))
      (by simp; omega)
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      at len all
    have c : Extension.certify m ev = true := by
      simp only [Extension.certify, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, List.all_eq_true,
        List.mem_range]
      exact ⟨⟨by simpa using h.1, len⟩, fun i hi => all i (len ▸ hi)⟩
    simp [rationalRoot, eq, c]
end

/-- The integers modulo p with a root of an irreducible polynomial adjoined. -/
def primeRoot (p : Nat) (cs : List Int) : Option Number.Field :=
  if hp : Prime.test p = true then
    haveI : NeZero p := ⟨by have := (Prime.of_test hp).1; omega⟩
    let m : List (Fin p) := cs.map fun c => Lean.Grind.Ring.intCast.intCast c
    if h : Extension.finite (List.finRange p) m = true then
      some (Number.adjoin (Number.modulo p (Prime.of_test hp)) m
        ((Extension.finite_iff (all := List.finRange p) List.mem_finRange m).mp h))
    else none
  else none

/-- A field: the rationals, the integers modulo a prime, or one of these with a root. -/
def numberField : Data → Option Number.Field
  | e!["rationals"] => some Number.rationals
  | e!["modulo", p] => (nat p).bind primeField
  | e!["adjoin", e!["rationals"] | cs] => (each int cs).bind rationalRoot
  | e!["adjoin", e!["modulo", p] | cs] => (nat p).bind fun p => (each int cs).bind (primeRoot p)
  | _ => none

/-- A scalar of a field, built from integers and its root. -/
def fieldScalar (K : Number.Field) : Data → Option (Option K.carrier)
  | e!["root"] => some K.root
  | e!["neg", a] => do some ((← fieldScalar K a).map fun x => -x)
  | e!["pow", a, k] => do
    let a ← fieldScalar K a; let k ← nat k
    some (a.map fun x => x ^ k)
  | e!["div", a, b] => do
    let a ← fieldScalar K a; let b ← fieldScalar K b
    some (a.bind fun x => b.bind fun y => if y = 0 then none else some (x / y))
  | e!["add", a, b] => do
    let a ← fieldScalar K a; let b ← fieldScalar K b
    some (a.bind fun x => b.map fun y => x + y)
  | e!["sub", a, b] => do
    let a ← fieldScalar K a; let b ← fieldScalar K b
    some (a.bind fun x => b.map fun y => x - y)
  | e!["mul", a, b] => do
    let a ← fieldScalar K a; let b ← fieldScalar K b
    some (a.bind fun x => b.map fun y => x * y)
  | d => do some (some (Lean.Grind.Ring.intCast.intCast (← int d) : K.carrier))
termination_by structural d => d

/-- `len` scalars after the word `tag`. -/
def fieldColumn (K : Number.Field) (tag len : Nat) : Data → Option (List (Option K.carrier))
  | .list (.cons (.word w) xs) =>
    if w = tag then (each (fieldScalar K) xs).bind (exactly len) else none
  | _ => none

def fieldsolveQuery (K : Number.Field) (n : Nat) : Data → Option (Elimination.Query K.carrier)
  | e!["rank"] => some .rank
  | e!["nullity"] => some .nullity
  | e!["consistent"] => some .consistent
  | e!["determined"] => some .determined
  | e!["solution", i] => do some (.solution (← below n i))
  | e!["particular", i] => do some (.particular (← below n i))
  | e!["isfree", i] => do some (.isFree (← below n i))
  | e!["kernel", j, i] => do some (.kernel (← below n j) (← below n i))
  | e!["specified", i, v] => do some (.specified (← below n i) (← fieldColumn K w!"values" n v))
  | _ => none

/-- A linear system over a field: each equation lists its right-hand side first. -/
def fieldsolve : Items → Option Values
  | i![k, e!["part", j], n, e!["equations" | rows] | qs] => (numberField k).bind fun K => do
    let n ← nat n
    let j ← below (Exact.parts (0 : K.carrier)).length j
    some (FieldSystem.reading K j n (← each (fieldColumn K w!"equation" (n + 1)) rows)
      (← each (fieldsolveQuery K n) qs))
  | _ => none

/-- The integers modulo p with a root adjoined, as a finite ring. -/
def galoisRing (p : Nat) (cs : List Int) : Option Number.Ring :=
  if hp : Prime.test p = true then
    haveI : NeZero p := ⟨by have := (Prime.of_test hp).1; omega⟩
    let m : List (Fin p) := cs.map fun c => Lean.Grind.Ring.intCast.intCast c
    if h : Extension.finite (List.finRange p) m = true then
      some (Number.galois p (Prime.of_test hp) m
        ((Extension.finite_iff (all := List.finRange p) List.mem_finRange m).mp h))
    else none
  else none

/-- A commutative ring: the integers, residues, a field, or a ring with a root. -/
def numberRing : Data → Option Number.Ring
  | e!["integers"] => some Number.integers
  | e!["residues", n] => (nat n).bind fun n =>
    if h : 2 ≤ n then some (@Number.residues n ⟨by omega⟩) else none
  | e!["rationals"] => some (Number.Field.infinite Number.rationals)
  | e!["modulo", p] => (nat p).bind fun p =>
    if h : Prime.test p = true then some (Number.prime p (Prime.of_test h)) else none
  | e!["adjoin", e!["rationals"] | cs] =>
    (each int cs).bind fun cs => (rationalRoot cs).map Number.Field.infinite
  | e!["adjoin", e!["modulo", p] | cs] => (nat p).bind fun p => (each int cs).bind (galoisRing p)
  | e!["extend", r | cs] => (numberRing r).bind fun R => (each int cs).map fun cs =>
    Number.extend R (cs.map fun c => Lean.Grind.Ring.intCast.intCast c)
  | _ => none
termination_by structural d => d

/-- Whether a ring is a field. -/
def isField : Data → Bool
  | e!["rationals"] | e!["modulo", _] | e!["adjoin" | _] => true
  | _ => false

mutual
/-- Whether a calculation divides. -/
def divides : Data → Bool
  | .word w => Nat.beq w w!"div"
  | .list xs => divideAny xs
  | _ => false
termination_by structural x => x
def divideAny : Items → Bool
  | .nil => false
  | .cons x xs => divides x || divideAny xs
termination_by structural x => x
end

/-- A scalar of a ring. `root k` is the root adjoined k steps before the last. -/
def ringScalar (R : Number.Ring) : Data → Option (Option R.carrier)
  | e!["root"] => some R.roots[0]?
  | e!["root", k] => do some R.roots[← nat k]?
  | e!["neg", a] => do some ((← ringScalar R a).map fun x => -x)
  | e!["pow", a, k] => do
    let a ← ringScalar R a; let k ← nat k
    some (a.map fun x => x ^ k)
  | e!["div", a, b] => do
    let a ← ringScalar R a; let b ← ringScalar R b
    some (a.bind fun x => b.bind fun y => R.divide x y)
  | e!["add", a, b] => do
    let a ← ringScalar R a; let b ← ringScalar R b
    some (a.bind fun x => b.map fun y => x + y)
  | e!["sub", a, b] => do
    let a ← ringScalar R a; let b ← ringScalar R b
    some (a.bind fun x => b.map fun y => x - y)
  | e!["mul", a, b] => do
    let a ← ringScalar R a; let b ← ringScalar R b
    some (a.bind fun x => b.map fun y => x * y)
  | d => do some (some (Lean.Grind.Ring.intCast.intCast (← int d) : R.carrier))
termination_by structural d => d

/-- Exponents in coordinate order. -/
def ringKey (n : Nat) (es : Items) : Option (RingPolynomial.Key n) := do
  let es ← each nat es
  if h : es.length = n then some ⟨es, h⟩ else none

/-- A polynomial in n variables over a ring. -/
def ringPolynomial (R : Number.Ring) (n : Nat) : Data → Option (Option (RingPolynomial.Expr n R.carrier))
  | e!["monomial" | es] => do some (some (.monomial (← ringKey n es)))
  | e!["mul", a, b] => do
    let a ← ringPolynomial R n a; let b ← ringPolynomial R n b
    some (Option.bind a fun u => Option.map (fun v => RingPolynomial.Expr.mul u v) b)
  | e!["sub", a, b] => do
    let a ← ringPolynomial R n a; let b ← ringPolynomial R n b
    some (Option.bind a fun u => Option.map (fun v => RingPolynomial.Expr.sub u v) b)
  | e!["add", a, b] => do
    let a ← ringPolynomial R n a; let b ← ringPolynomial R n b
    some (Option.bind a fun u => Option.map (fun v => RingPolynomial.Expr.add u v) b)
  | e!["pow", a, k] => do
    let a ← ringPolynomial R n a; let k ← nat k
    some (Option.map (fun u => RingPolynomial.Expr.pow u k) a)
  | e!["neg", a] => do
    some (Option.map (fun u => RingPolynomial.Expr.mul (.const (-1)) u) (← ringPolynomial R n a))
  | d => do some (Option.map (RingPolynomial.Expr.const (n := n)) (← ringScalar R d))
termination_by structural d => d

/-- Only the points of a finite ring can be tried, as `functional` does. -/
def ringpolyQuery (R : Number.Ring) (n : Nat) : Data → Option (RingPolynomial.Query n R.carrier)
  | e!["evaluate" | xs] => do some (.evaluate (← exactly n (← each (ringScalar R) xs)))
  | e!["identity", q] => do some (.identity (← ringPolynomial R n q))
  | e!["functional", q] => do
    let q ← ringPolynomial R n q
    if R.elements.isSome then some (.functional q) else none
  | e!["coefficient" | es] => do some (.coefficient (← ringKey n es))
  | e!["coefficients"] => some .coefficients
  | _ => none

/-- A polynomial over a ring and what is asked about it. Only a field has a division. -/
def ringpoly : Items → Option Values
  | i![r, e!["part", j], n, p | qs] => (numberRing r).bind fun R => do
    if !isField r && (divides p || divideAny qs) then none else
    let n ← nat n
    let j ← below (Exact.parts (0 : R.carrier)).length j
    some (RingPolynomial.reading R j n (← ringPolynomial R n p) (← each (ringpolyQuery R n) qs))
  | _ => none

end Problema.Reading
