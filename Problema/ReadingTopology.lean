import Problema.Reading
import Problema.Compact
import Problema.Topology
import Problema.Connected
import Problema.Homeomorphism
import Problema.Measure
/-!
The dictionary for compactness, finite topologies and measures.
-/

noncomputable section
namespace Problema.Reading
variable [Parameters]

/-! ### Compact sets of points and converging tails -/

def tail : Data → Option (Option Compact.Tail)
  | e!["point", x] => do some (Compact.tail (← fraction x) (some (0 : Rat)))
  | e!["tail", x, y] => do some (Compact.tail (← fraction x) (← fraction y))
  | _ => none

def ball : Data → Option (Option Compact.Ball)
  | e!["ball", c, r] => do some (Compact.ball (← fraction c) (← fraction r))
  | _ => none

def compactnessQuery : Data → Option (Option Compact.Query)
  | e!["iscompact"] => some (some .compact)
  | e!["missinglimits"] => some (some .missing)
  | e!["gaps" | bs] => do let bs ← each ball bs; some ((bs.mapM id).map .gaps)
  | e!["covers" | bs] => do let bs ← each ball bs; some ((bs.mapM id).map .covers)
  | _ => none

def compactness : Items → Option Values
  | i![e!["tails" | ts] | qs] => do
    some (Compact.reading (← each tail ts) (← each compactnessQuery qs))
  | _ => none

/-! ### Finite spaces -/

/-- The points of `points(0, 2)` in a space with n points. -/
def region (n : Nat) (s : Data) : Option (Topology.Region n) := do
  let ids ← labels n w!"points" s
  some fun x => decide (x.val ∈ ids)

/-- The number of points of a space and the sets that generate its open sets. -/
def space : Data → Option ((n : Nat) × Topology.Family n)
  | e!["space", n | gs] => do let n ← nat n; some ⟨n, ← each (region n) gs⟩
  | _ => none

/-- A set of points, all points, or the points where a value is below a level. -/
def subset (n : Nat) : Data → Option (Option (Topology.Region n))
  | e!["sublevel", t, v] => do some (Topology.below (← fraction t) (← numbers n w!"values" v))
  | e!["whole"] => some (some fun _ => true)
  | s => do some (some (← region n s))

def selection (n : Nat) : Data → Option (Topology.Selection n)
  | e!["neighborhood", x] => do some (.neighborhood (← place n x))
  | e!["closure", s] => do some (.closure (← selection n s))
  | e!["interior", s] => do some (.interior (← selection n s))
  | e!["boundary", s] => do some (.boundary (← selection n s))
  | e!["whole"] => none
  | s => do some (.given (← subset n s))
termination_by structural s => s

def topologyQuery (n : Nat) : Data → Option (Topology.Query n)
  | e!["members", s] => do some (.members (← selection n s))
  | e!["size", s] => do some (.size (← selection n s))
  | e!["open", s] => do some (.isOpen (← selection n s))
  | e!["closed", s] => do some (.isClosed (← selection n s))
  | e!["basis" | gs] => do some (.basis (← each (region n) gs))
  | e!["continuous", t, f] => do
    let ⟨m, gs⟩ ← space t
    some (.continuous m gs (← entries (← places m w!"map" f)))
  | _ => none

def topology : Items → Option Values
  | i![s | qs] => do
    let ⟨n, gs⟩ ← space s
    some (Topology.reading n gs (← each (topologyQuery n) qs))
  | _ => none

def componentsQuery (n : Nat) : Data → Option (Connected.Query n)
  | e!["component", x] => do some (.component (← place n x))
  | e!["same", x, y] => do some (.same (← place n x) (← place n y))
  | e!["clopen", s] => do some (.clopen (← region n s))
  | e!["connected"] => some .connected
  | e!["componentcount"] => some .count
  | e!["sizes"] => some .sizes
  | e!["representatives"] => some .representatives
  | e!["clopencount"] => some .clopencount
  | _ => none

def components : Items → Option Values
  | i![s, a | qs] => do
    let ⟨n, gs⟩ ← space s
    some (Connected.reading n gs (← subset n a) (← each (componentsQuery n) qs))
  | _ => none

/-- A space whose generating sets can also be given by levels. -/
def levels : Data → Option ((n : Nat) × Option (Topology.Family n))
  | e!["space", n | gs] => do
    let n ← nat n
    let gs ← each (fun | e!["whole"] => none | g => subset n g) gs
    some ⟨n, gs.mapM id⟩
  | _ => none

def homeomorphismQuery (n : Nat) : Data → Option (Homeomorphism.Query n)
  | e!["homeomorphic", t] => do let ⟨m, gs⟩ ← levels t; some (.homeomorphic m gs)
  | e!["images", t, x] => do let ⟨m, gs⟩ ← levels t; some (.images m gs (← place n x))
  | e!["check", t, f] => do
    let ⟨m, gs⟩ ← levels t
    some (.check m gs (← entries (← places m w!"map" f)))
  | e!["kolmogorov"] => some .kolmogorov
  | e!["profile"] => some .profile
  | e!["frequency", q] => do some (.frequency (← fraction q))
  | _ => none

def homeomorphism : Items → Option Values
  | i![s | qs] => do
    let ⟨n, gs⟩ ← levels s
    some (Homeomorphism.reading n gs (← each (homeomorphismQuery n) qs))
  | _ => none

/-! ### Measures on finite spaces -/

def measureQuery (n : Nat) : Data → Option (Measure.Query n)
  | e!["event", s] => do some (.event (← region n s))
  | e!["mass", s] => do some (.mass (← region n s))
  | e!["inner", s] => do some (.inner (← region n s))
  | e!["outer", s] => do some (.outer (← region n s))
  | e!["atom", x] => do some (.atom (← place n x))
  | e!["measurable", v] => do some (.measurable (← numbers n w!"values" v))
  | e!["integrate", v] => do some (.integrate (← numbers n w!"values" v))
  | _ => none

def measure : Items → Option Values
  | i![s, w | qs] => do
    let ⟨n, gs⟩ ← space s
    some (Measure.reading n gs (← numbers n w!"weights" w) (← each (measureQuery n) qs))
  | _ => none


end Problema.Reading
