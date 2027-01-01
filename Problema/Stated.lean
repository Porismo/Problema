import Problema.StatedCore
import Problema.Meaning
/-!
Dictionary-level helpers for `Stated`, linking a single topic reading to the
whole dictionary `Problema.meaning`.
-/

namespace Problema

/-- What a JSON text means. -/
noncomputable def Json.meaning [Parameters] (text : String) : Option Reference :=
  (Json.question text).bind Problema.meaning

/-- What an English text means. -/
noncomputable def Wording.meaning [Parameters] (text : String) : Option Reference :=
  (Wording.read text).bind Problema.meaning

variable {X A : Type} {topic : Topic} {json english : String} {reference : Meaning X A}

namespace Stated

theorem json_meaning [Parameters] (listed : topic ∈ dictionary)
    (h : Stated topic json english reference) : Json.meaning json = some ⟨X, A, reference⟩ := by
  obtain ⟨q, hj, -, hm⟩ := h
  rw [Json.meaning, hj]
  exact Topic.whole listed hm

theorem english_meaning [Parameters] (listed : topic ∈ dictionary)
    (h : Stated topic json english reference) :
    Wording.meaning english = some ⟨X, A, reference⟩ := by
  obtain ⟨q, -, he, hm⟩ := h
  rw [Wording.meaning, he]
  exact Topic.whole listed hm

end Stated

end Problema
