module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Equivalence
import OAI.NumberTheory.Langlands.LatticeModifications.DayPlusLaw.ClosePlus
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.BookClose

/-!
# Equivalence on a face
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open Supply Lab

variable [Serre.Available.{0}]
variable {I ν : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable {U : UFrame I} {x : Years K T} {p : x.Buttons} {s : ℕ → ℕ} {d : Deck U}
  {F G : Face} {m : T.Records}

theorem face_entry
    (a : x.Age U p s d F m) (b : x.Age U p s d G m)
    (sub : F ⊆ G) (slots : F.slots = G.slots)
    {f : (G → ℝ) →ₗ[ℝ] (ν → ℝ)}
    (factors : (x.venue U .direct G m).P.Nominal f)
    (inside : ∃ y v, G.cone.Pos v ∧ f ((F.route G).vec y) = f v) :
    x.EquivalenceOnFace (U := U) F G m f := by
  have := DayLaw.proved
  have := DayPlusLaw.proved
  have := BookLaw.proved
  have := haveCanvasLaw
  exact entry_equivalence a b sub slots factors inside

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
