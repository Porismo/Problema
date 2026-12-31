import Problema.MeaningCore
import Problema.MeaningRatio
import Problema.MeaningSets
import Problema.ReadingAlgebra
import Problema.ReadingAnalysis
import Problema.ReadingTopology
import Problema.ReadingGeometry
import Problema.ReadingChance
import Problema.ReadingCombinatorics
import Problema.ReadingTemplates
/-!
What a question means across all enabled domain packs.
-/

noncomputable section
namespace Problema
variable [Parameters]

namespace Topic

/-! Algebra. -/
def linsolve : Topic := family w!"linsolve" Reading.linsolve
def fieldsolve : Topic := family w!"fieldsolve" Reading.fieldsolve
def subspaces : Topic := family w!"subspaces" Reading.subspaces
def spectrum : Topic := family w!"spectrum" Reading.spectrum
def factors : Topic := family w!"factors" Reading.factors
def polyroots : Topic := family w!"polyroots" Reading.polyroots
def matrices : Topic := family w!"matrices" Reading.matrices
def polynomial : Topic := family w!"polynomial" Reading.polynomial
def ringpoly : Topic := family w!"ringpoly" Reading.ringpoly
def equations : Topic := family w!"equations" Reading.equations
def polysys : Topic := family w!"polysys" Reading.polysys
def radicals : Topic := family w!"radicals" Reading.radicals
def finitegroups : Topic := family w!"finitegroups" Reading.finitegroups
def rings : Topic := family w!"rings" Reading.rings
def extensions : Topic := family w!"extensions" Reading.extensions
def symmetry : Topic := family w!"symmetry" Reading.symmetry
def trigpoly : Topic := family w!"trigpoly" Reading.trigpoly
def divisors : Topic := family w!"divisors" Reading.divisors
def nonlinear : Topic := family w!"nonlinear" Reading.nonlinear
def summation : Topic := family w!"summation" Reading.summation
def recurrence : Topic := family w!"recurrence" Reading.recurrence
def generating : Topic := family w!"generating" Reading.generating
def counting : Topic := family w!"counting" Reading.counting

/-! Analysis and topology. -/
def approach : Topic := family w!"approach" Reading.approach
def continuity : Topic := family w!"continuity" Reading.continuity
def derivatives : Topic := family w!"derivatives" Reading.derivatives
def integrals : Topic := family w!"integrals" Reading.integrals
def convergence : Topic := family w!"convergence" Reading.convergence
def ode : Topic := family w!"ode" Reading.ode
def pde : Topic := family w!"pde" Reading.pde
def evolution : Topic := family w!"evolution" Reading.evolution
def signs : Topic := family w!"signs" Reading.signs
def piecewise : Topic := family w!"piecewise" Reading.piecewise
def regions : Topic := family w!"regions" Reading.regions
def projections : Topic := family w!"projections" Reading.projections
def compactness : Topic := family w!"compactness" Reading.compactness
def topology : Topic := family w!"topology" Reading.topology
def components : Topic := family w!"components" Reading.components
def homeomorphism : Topic := family w!"homeomorphism" Reading.homeomorphism
def measure : Topic := family w!"measure" Reading.measure

/-! Geometry. -/
def coordinate : Topic := family w!"coordinate" Reading.coordinate
def plane : Topic := family w!"plane" Reading.plane
def triangles : Topic := family w!"triangles" Reading.triangles
def rotations : Topic := family w!"rotations" Reading.rotations
def solids : Topic := family w!"solids" Reading.solids

/-! Chance. -/
def probabilities : Topic := family w!"probabilities" Reading.probabilities
def moments : Topic := family w!"moments" Reading.moments
def regression : Topic := family w!"regression" Reading.regression
def estimation : Topic := family w!"estimation" Reading.estimation
def inference : Topic := family w!"inference" Reading.inference
def distribution : Topic := family w!"distribution" Reading.distribution

/-! Logic. -/
def quantified : Topic := family w!"quantified" Reading.quantified
def induction : Topic := family w!"induction" Reading.induction
def conjectures : Topic := family w!"conjectures" Reading.conjectures
def runs : Topic := family w!"runs" Reading.runs

/-! Graphs. -/
def walks : Topic := family w!"walks" Reading.walks

end Topic

/-- The whole dictionary. -/
def dictionary : List Topic := [
  .integer, .ratio, .domains, .integers, .booleans, .sets, .values, .linsolve, .fieldsolve,
  .subspaces, .spectrum, .factors, .polyroots, .matrices, .polynomial, .ringpoly, .equations,
  .polysys, .radicals, .finitegroups, .rings, .extensions, .symmetry, .trigpoly, .divisors,
  .nonlinear, .summation, .recurrence, .generating, .counting, .approach, .continuity, .derivatives,
  .integrals, .convergence, .ode, .pde, .evolution, .signs, .piecewise, .regions, .projections,
  .compactness, .topology, .components, .homeomorphism, .measure, .coordinate, .plane, .triangles,
  .rotations, .solids, .probabilities, .moments, .regression, .estimation, .inference,
  .distribution, .quantified, .induction, .conjectures, .walks, .runs]

/-- The words of the dictionary. -/
def Topic.words : List Nat := [
  w!"integer", w!"ratio", w!"domains", w!"integers", w!"booleans", w!"sets", w!"values",
  w!"linsolve", w!"fieldsolve", w!"subspaces", w!"spectrum", w!"factors", w!"polyroots",
  w!"matrices", w!"polynomial", w!"ringpoly", w!"equations", w!"polysys", w!"radicals",
  w!"finitegroups", w!"rings", w!"extensions", w!"symmetry", w!"trigpoly", w!"divisors",
  w!"nonlinear", w!"summation", w!"recurrence", w!"generating", w!"counting", w!"approach",
  w!"continuity", w!"derivatives", w!"integrals", w!"convergence", w!"ode", w!"pde", w!"evolution",
  w!"signs", w!"piecewise", w!"regions", w!"projections", w!"compactness", w!"topology",
  w!"components", w!"homeomorphism", w!"measure", w!"coordinate", w!"plane", w!"triangles",
  w!"rotations", w!"solids", w!"probabilities", w!"moments", w!"regression", w!"estimation",
  w!"inference", w!"distribution", w!"quantified", w!"induction", w!"conjectures", w!"walks", w!"runs"]

theorem Topic.words_eq : dictionary.map Topic.word = words := rfl

omit [Parameters] in
theorem Topic.words_distinct : words.Nodup := by decide +kernel

/-- What a question means: the entry of its topic. -/
def meaning (q : Statement) : Option Reference :=
  (dictionary.find? fun t => t.word == q.topic).bind fun t => t.read q

/-- A meaning under one topic is the meaning in the whole dictionary. -/
theorem Topic.whole {t : Topic} (h : t ∈ dictionary) {q : Statement} {r : Reference}
    (hr : t.meaning q = some r) : Problema.meaning q = some r := by
  unfold Topic.meaning at hr
  split at hr
  · next e =>
    unfold Problema.meaning
    rw [e, Topic.find dictionary (Topic.words_eq ▸ Topic.words_distinct) h]
    exact hr
  · contradiction

end Problema

