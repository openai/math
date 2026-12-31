module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Ordinary
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Chart.OnShort.Short
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Melody
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Loose
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Chinook
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosurePlateau
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WesterlyClosure
import OAI.NumberTheory.Langlands.AG.UltraClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WhippedEnd
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MotionProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TubeProof

/-! # Ordinary models and sweep tracking -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model

open AlgebraicGeometry.Langlands

attribute [local instance]
  plateauAPI landAPI westerlyLawTheorem seamLaw
  motionAPI readingAPI tubeAPI AG.ultraChartedTheorem

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S} {N : Precision S}
  {F : FieldOver R.toGround} {C : Scene S F} {M : Model O T}
  {D : Setting R} {r : Reading D O} {ct : M.deck.Activation r C}

theorem offerActivation (ok : M.Valid)
    {t : unitBall F.K} (hp : 0 < -Real.log ‖t‖)
    (ht : ∃ e, C.At (T.offset N t e)) (r : Reading D O) :
    ∃ ct : M.deck.Activation r C, ct.t = t := by
  exact offerActivation_api ok hp ht r

theorem modeling (ok : M.Valid) (loose : M.Loose N) :
    ∃ P : M.deck.Spar, M.deck.Valid ∧
      ∀ {D : Setting R} {r : Reading D O}
        {F : FieldOver R.toGround} {C : Scene S F} (ct : M.deck.Activation r C),
        (∃ e, C.At (T.offset N ct.t e)) →
        (Sampling.World.plain C).Compatible ct P ∧
        ∃ cr : M.deck.Crest ct, cr.Correct P ∧ Sampling.Total cr := by
  obtain ⟨P,h,g⟩ := modeling_api ok loose
  refine ⟨P,h,?_⟩
  intro D r F C ct ht
  exact ⟨(g ct ht).1, _, (g ct ht).2⟩

theorem chinook [HarborAPI] (ok : M.Valid) (loose : M.Loose N)
    (tuned : ∃ e, C.At (T.offset N ct.t e))
    {K : CFF.FunctionField R.k} {L : Finset K.Places}
    {bg : BG M.deck.special K L} (j : M.deck.Chart bg) :
    j.OnShort ct fun a =>
      (∃ b N, a.path.Harbor b N) ∧
      ∀ d ∈ bg.event r, ∀ z, ∃ f : C.Framed,
        f.strings = a.path.strings z ∧ ct.root d f 0 = bg.center (a.Γ.branch z).w := by
  exact chinook_api ok loose tuned j

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model
