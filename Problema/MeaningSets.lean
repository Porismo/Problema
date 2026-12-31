import Problema.MeaningCore
import Problema.ReadingSets

noncomputable section
namespace Problema.Reading
variable [Parameters]

/-- Each name stands for a set or a relation on finite universes. -/
def sets (q : Statement) : Option Reference :=
  match q.scope with
  | .sets us vs => (universes us).bind fun us => (each (declaration us) vs).bind fun ds =>
    if distinct (us.map (·.1)) && distinct (ds.map (·.1)) then
      let layout := Sets.layout (schema us ds)
      let names := chosen us ds layout.decode
      let holds (d : Data) : Option (Logic.Bits layout.width → Prop) :=
        (condition (relation us names) d).map fun p r => p r = true
      (holds q.rule).bind fun p =>
        asked none p .classifySize (objective names) holds q.request
    else none
  | _ => none


/-- Each name stands for true or false. -/
def booleans (q : Statement) : Option Reference :=
  match q.scope with
  | .booleans ns => (names ns).bind fun ns =>
    if distinct ns then
      let holds (d : Data) : Option (Logic.Bits ns.length → Prop) :=
        (condition (bit ns.length ns) d).map fun p r => p r = true
      (holds q.rule).bind fun p =>
        asked none p .classifySize
          (fun
            | e!["weights" | ws] => (each int ws).bind fun ws =>
              if ws.length = ns.length then some (weight ns.length ws) else none
            | _ => none)
          holds q.request
    else none
  | _ => none



end Problema.Reading

namespace Problema.Topic
variable [Parameters]
def booleans : Topic := ⟨w!"booleans", Reading.booleans⟩
def sets : Topic := ⟨w!"sets", Reading.sets⟩
end Problema.Topic
