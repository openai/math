module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.ProductSolo
import OAI.Analysis.Langlands.PSquare.Round

/-! Invariant positive tensor. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Product

open Analysis.Langlands

attribute [local instance low] InnerProductSpace.complexToReal
variable {G : Ground} {H : Harmonic G.K}

theorem HasVoice.nontrivial (h : HasVoice G H) : Nontrivial H :=
  let ⟨V,_,_nt,_⟩ := h
  (Subtype.val_injective (p := (· ∈ V))).nontrivial

theorem HasVoice.tensor [ContinuousConstSMul G.Z G.Pt] (h : HasVoice G H) :
    ∃ t : PSquare ℝ H, PSquare.trace t = 1 ∧
      (∃ (c : ℝ) (n : ℕ) (x : Fin n → H), 0 < c ∧ t = c • ∑ i, PSquare.sq ℝ (x i)) ∧
      ∀ J, (t, 0) ∈ invariants G H J := by
  obtain ⟨V,fd,nt,hV⟩ := h
  let W := V.restrictScalars ℝ
  have : FiniteDimensional ℝ W := (FiniteDimensional.trans ℝ ℂ V)
  have : Nontrivial W := nt
  obtain ⟨t,one,pos,inv⟩ := PSquare.exists_trace_one W
  refine ⟨t,one,pos,fun J z => Prod.ext (inv (unitPull G H z.val) ?_ ?_)
    (map_zero (translate G z.val))⟩
  · exact (show H →ₗᵢ[ℝ] H from ⟨(unitPull G H z.val).toLinearMap, H.unitary _⟩).isometry
  · exact fun _ => hV _

end OAI.NumberTheory.Langlands.FundamentalCurve.Product
