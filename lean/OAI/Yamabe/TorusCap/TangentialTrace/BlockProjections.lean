module

public import OAI.Yamabe.TorusCap.FullTrace.Identities
public import OAI.Yamabe.TorusCap.Spectrum.BandData
import OAI.Yamabe.TorusCap.SpectralDecomposition

namespace OAI

/-!
# Block formulas for physical projections
-/

namespace Yamabe.TorusCap.TangentialTrace
public section

open scoped RealInnerProductSpace

lemma block_projection (k t s u) : block k (projection t s u) = projectionBand t s k (block k u) :=
  (SpectralAnalysis.block_proj k t s u)

lemma coulomb_iff_block (t) (u : TangentialTrace) : Coulomb t u ↔ ∀ k, divBlock t k (block k u) = 0 :=
  (SpectralAnalysis.coulomb_iff t u)

lemma inner_projectionBand (t s k x y) :
    ⟪projectionBand t s k x, y⟫ = ⟪x, projectionBand t s k y⟫ :=
  ((SpectralAnalysis.slab k).inner_P t s x y)

lemma projectionBand_projectionBand (t s r k x) :
    projectionBand t s k (projectionBand t r k x) = if s = r then projectionBand t s k x else 0 :=
  ((SpectralAnalysis.slab k).orth t s r x)

lemma projectionBand_split (t k x) :
    projectionBand t .positive k x + projectionBand t .negative k x +
      projectionBand t .longitudinal k x + projectionBand t .low k x = x :=
  ((SpectralAnalysis.slab k).total t x)

lemma hessianBlock_projectionBand (t s k x) :
    hessianBlock t k (projectionBand t s k x) = projectionBand t s k (hessianBlock t k x) :=
  ((SpectralAnalysis.slab k).B_comm t s x)

lemma hessianBlock_projectionBand_lowMode (t k x) : hessianBlock t k
    (projectionBand t .low k x) = 0 :=
  ((SpectralAnalysis.slab k).B_lowMode t x)

lemma hessianBlock_projectionBand_longitudinal (t k x) : hessianBlock t k
    (projectionBand t .longitudinal k x) = 0 :=
  ((SpectralAnalysis.slab k).B_longitudinal t x)

lemma projectionBand_longitudinal_zero (t k x) :
    projectionBand t .longitudinal k x = 0 ↔ divBlock t k x = 0 :=
  ((SpectralAnalysis.slab k).longitudinal_zero t x)

lemma energy_projectionBand_pos_nonneg (t k x) :
    0 ≤ ⟪hessianBlock t k (projectionBand t .positive k x), projectionBand t .positive k x⟫ :=
  ((SpectralAnalysis.slab k).pos_nonneg t x)

lemma energy_projectionBand_neg_nonpos (t k x) :
    ⟪hessianBlock t k (projectionBand t .negative k x), projectionBand t .negative k x⟫ ≤ 0 :=
  ((SpectralAnalysis.slab k).neg_nonpos t x)

end
end Yamabe.TorusCap.TangentialTrace

end OAI
