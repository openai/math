module

public import OAI.NumberTheory.Langlands.LatticeModifications.Trip
public import OAI.NumberTheory.Langlands.LatticeModifications.Daisle
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Style.Sky
import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Further

/-!
# Ordinary license criterion

From a common ripe test (`Globe`), we can set up a single agenda
for the whole lineup; viability holds with any matching regulator.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Billet.Lineup

open ArithmeticIntersections Arith Supply WireSys

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [RankQuotients.{0}]
  {W : Palace S} {I : Type}

theorem knot_of_globe (L : Lineup W I) (J : S.Leg → Bool) (hot : Basin.Hot L J)
    (h : Face) (X) (ne : h.Nonempty)
    (hx : ∀ d, (L.style J).Short (L.donor d).p h X)
    (globe : Legation.Globe (L.pack h X).row h) :
    L.Knot h X := by
  obtain ⟨q, g⟩ := globe
  refine ⟨Tender.agenda q, ?_⟩
  intro d sched offset disp
  exact Legation.viable _ q
    ⟨ne, ((hot d).sky (hx d).clear).near, rfl, disp⟩ rfl
    fun U => ⟨(g U).1, (g U).2 d⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Billet.Lineup
