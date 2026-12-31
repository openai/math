module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.API
import OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.RectPrice
import OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.Trace
import Mathlib.Analysis.Matrix.PosDef

/-! # The numerical rank bound -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper

open ED Matrix
open scoped ComplexOrder

public theorem numericAPI : NumericAPI where
  rank_le {ι} _ {x y b G β} M hm hs hc := by
    classical
    obtain ⟨f,hf,h0,hf'⟩ := hm.price_sq hs le_rfl hc
    obtain ⟨P,hp,eq⟩ := hf'.exists_rect .univ
    have hp0 : P 0 = 0 := by simpa [h0] using eq 0 (Set.mem_univ _)
    have touch := hs.contact hp.poly hp0 (β := β) (fun W => by
      rw [eq W (Set.mem_univ _)]
      exact_mod_cast hf W)
    have h := hs.psd.isHermitian
    rw [h.rank_eq_card_non_zero_eigs]
    refine trace_test hp touch (fun i => (Real.sqrt (h.eigenvalues i.val))⁻¹ •
      ⇑(h.eigenvectorBasis i.val)) ?_
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    rw [mulVec_smul,h.mulVec_eigenvectorBasis, dotProduct_comm,
      smul_dotProduct,smul_dotProduct, star_smul, dotProduct_smul,
      ← EuclideanSpace.inner_eq_star_dotProduct]
    rw [orthonormal_iff_ite.mp h.eigenvectorBasis.orthonormal]
    by_cases hij : i = j
    · subst j
      have hpos := (hs.psd.eigenvalues_nonneg i).lt_of_ne hi.symm
      simp
      field_simp
      exact_mod_cast (Real.sq_sqrt hpos.le).symm
    · simp [hij]

end OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper
