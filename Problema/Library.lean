import Problema.Verdict
import Problema.Stated
import Lean.Elab.Command
import Lean.Meta.Tactic.Delta
/-!
All families of the general language. One line registers a family: its word, its reading in
the dictionary and the namespaces that solve it. The reading defines the results. The
calculation is the same reading with `solve` in place of `reading`, and the theorem `exact`
of each namespace proves that both give the same results.

`Library.solids` is the family by definition, and `Solver.solids` adds its calculation. A
certificate states what `Library` says and brings only the solvers that it uses.
-/

namespace Problema.General.Library
open Lean Meta Elab Command Term

/-- `X.reading = X.solve` as an equation between functions, from the theorem `X.exact`. -/
private def solved (x : Name) : MetaM Lean.Expr := do
  let exact ← mkConstWithFreshMVarLevels (x ++ `exact)
  forallTelescope (← inferType exact) fun xs _ => do
    let mut proof := mkAppN exact xs
    for x in xs.reverse do
      proof ← mkFunExt (← mkLambdaFVars #[x] proof)
    return proof

/-- `register solids := Reading.solids by Solid` defines the family `solids` and its solver. -/
elab "register " word:ident " := " read:term " by " spaces:ident,* : command =>
  runTermElabM fun _ => do
    let type ← elabType (← `(Items → Option Reading.Values))
    let read ← instantiateMVars (← elabTermEnsuringType read type)
    synthesizeSyntheticMVarsNoPostponing
    let read ← instantiateMVars read
    let mut run ← if spaces.getElems.isEmpty then pure read else
      match ← unfoldDefinition? read with
      | some body => pure body.headBeta
      | none => throwError "{read} is no definition"
    let mut proof ← mkEqRefl read
    for x in spaces.getElems do
      let x ← resolveGlobalConstNoOverload (mkIdent (x.getId ++ `reading))
      let equation ← solved x.getPrefix
      let some (kind, reading, solve) := (← inferType equation).eq?
        | throwError "{x} has no theorem exact"
      -- The namespace can be used by a definition that the reading calls.
      let open_ := run.getUsedConstants.contains x
      let env ← getEnv
      let run' ← if open_ then pure run else
        Core.betaReduce (← deltaExpand run fun n =>
          (env.find? n).any fun i => i.value?.any fun v => v.getUsedConstants.contains x)
      let body ← kabstract run' reading
      unless body.hasLooseBVars do throwError "{read} does not use {x}"
      let body := Lean.mkLambda `f .default kind body
      proof ← mkEqTrans proof (← mkCongrArg body equation)
      run := (mkApp body solve).headBeta
    let define (space type : Name) (value : Lean.Expr) (doc : String) := do
      let name := space ++ word.getId
      addDecl <| .defnDecl {
        name, levelParams := [], type := mkConst type, value, hints := .abbrev, safety := .safe }
      addDocStringCore name doc
      return mkConst name
    let code := word.getId.toString.toUTF8.toList.foldr (fun b n => n * 256 + b.toNat) 0
    let family ← define `Problema.General.Library ``Family
      (← mkAppM ``Family.mk #[mkRawNatLit code, read]) s!"The family `{word.getId}`."
    let _ ← define `Problema.General.Solver ``Solver
      (← mkAppM ``Solver.mk #[family, run, ← mkExpectedTypeHint proof (← mkEq read run)])
      s!"The family `{word.getId}` with its calculation."

register values := Reading.each Reading.fraction by
register linsolve := Reading.linsolve by LinearSystem
register fieldsolve := Reading.fieldsolve by FieldSystem
register subspaces := Reading.subspaces by Subspace
register spectrum := Reading.spectrum by Spectrum
register factors := Reading.factors by Factors
register polyroots := Reading.polyroots by PolynomialRoot
register matrices := Reading.matrices by Matrix
register polynomial := Reading.polynomial by Polynomial
register ringpoly := Reading.ringpoly by RingPolynomial
register equations := Reading.equations by Equation
register polysys := Reading.polysys by PolySystem
register radicals := Reading.radicals by Radical
register finitegroups := Reading.finitegroups by Group
register rings := Reading.rings by Ring
register extensions := Reading.extensions by Field
register symmetry := Reading.symmetry by Symmetry
register trigpoly := Reading.trigpoly by TrigIdentity
register divisors := Reading.divisors by Divisors
register nonlinear := Reading.nonlinear by Nonlinear
register summation := Reading.summation by Summation
register recurrence := Reading.recurrence by Recurrence
register generating := Reading.generating by Generating
register counting := Reading.counting by Counting
register approach := Reading.approach by FunctionLimit
register continuity := Reading.continuity by Continuous
register derivatives := Reading.derivatives by Derivative
register integrals := Reading.integrals by Integral
register convergence := Reading.convergence by Convergence
register ode := Reading.ode by ODE
register pde := Reading.pde by PDE
register evolution := Reading.evolution by Evolution
register signs := Reading.signs by SignChart
register piecewise := Reading.piecewise by Piecewise
register regions := Reading.regions by IntegerRegion
register projections := Reading.projections by IntProjection
register compactness := Reading.compactness by Compact
register topology := Reading.topology by Topology
register components := Reading.components by Connected
register homeomorphism := Reading.homeomorphism by Homeomorphism
register measure := Reading.measure by Measure
register coordinate := Reading.coordinate by Coordinate
register plane := Reading.plane by Plane
register triangles := Reading.triangles by Triangle
register rotations := Reading.rotations by Rotation
register solids := Reading.solids by Solid
register probabilities := Reading.probabilities by Probability
register moments := Reading.moments by Moment
register regression := Reading.regression by LeastSquares, Regression
register estimation := Reading.estimation by Estimation
register inference := Reading.inference by Inference
register distribution := Reading.distribution by Distribution
register quantified := Reading.quantified by Quantified
register induction := Reading.induction by Induction
register conjectures := Reading.conjectures by Conjecture
register walks := Reading.walks by Walks
register runs := Reading.runs by Runs

/-- Every family. -/
noncomputable def all : List Family := [
  values, linsolve, fieldsolve, subspaces, spectrum, factors, polyroots, matrices, polynomial,
  ringpoly, equations, polysys, radicals, finitegroups, rings, extensions, symmetry, trigpoly,
  divisors, nonlinear, summation, recurrence, generating, counting, approach, continuity,
  derivatives, integrals, convergence, ode, pde, evolution, signs, piecewise, regions,
  projections, compactness, topology, components, homeomorphism, measure, coordinate, plane,
  triangles, rotations, solids, probabilities, moments, regression, estimation, inference,
  distribution, quantified, induction, conjectures, walks, runs]

end Problema.General.Library
