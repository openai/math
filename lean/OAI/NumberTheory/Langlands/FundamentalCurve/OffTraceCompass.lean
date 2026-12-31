module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OffLaw.OffTraceLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Compass.Compass
import OAI.NumberTheory.Langlands.FundamentalCurve.OffIdentity.Transport

/-!
# Recovering individual place averages
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open _root_.NumberField _root_.MeasureTheory

variable {K L : Type}
    [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [Group L] [TopologicalSpace L] [GalCompact L] [Stabilizers L]
    {F : Type} [Field F] [NumberField F]

namespace Compass

variable (c : Compass K L) (ι : ClosureHom ℚ F)

lemma preimage_tags (v : Place F) : (c.field ι) ⁻¹' (Nu.tags L ι v) = Nu.tags K ι v := by
  ext z
  simp only [Set.mem_preimage, Nu.tags, Set.mem_ofPred_eq]
  rw [c.pt.surjective.exists]
  simp_rw [c.place, c.field_stabilizer]

lemma preimage_label (v : Place F) : (c.field ι) ⁻¹' (Nu.label L ι v) = Nu.label K ι v := by
  simp only [Nu.label, Set.preimage_sdiff, Set.preimage_iUnion, c.preimage_tags]

end Compass

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
    [HasContact K] [FullLocal K] [HasContact L] [FullLocal L]
    {V : HilbRep (TimeGroup K)} {V' : HilbRep (TimeGroup L)}

/-- Motion/place/time labels and the representation (up to intertwining CLE)
determine the place measures. Consequently they determine the local factors
and conductor: `Nu.fullEuler_comp`, `Nu.artin_comp`. -/
theorem OffLaw.transport (h : OffLaw V) (h' : OffLaw V') (c : Compass K L)
    (U : V ≃L[ℂ] V') (he : ∀ z x, U (V.ρ z x) = V'.ρ (c.z z) (U x))
    (ι : ClosureHom ℚ F) (v : Place F) :
    (nu K ι v).map (c.field ι) = nu L ι v := by
  have hs := (h.off ι).transport (h'.off ι) (c.field ι) (c.field_time ι) U
    (fun z x => he (ZF.subtype K ι z) x)
  rw [← h.nuLaw.separate, ← h'.nuLaw.separate, ← c.preimage_label, ← hs]
  exact ((c.field ι).toHomeomorph.measurableEmbedding.restrict_map ..).symm

end OAI.NumberTheory.Langlands.FundamentalCurve
