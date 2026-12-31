module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Quick

/-!
# Summing the weights
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Corona

variable (s : Corona L) {F G : Score L}

lemma hasSum_fiber {f : ℝ → ℝ} {i} (h : Integrable f (s.M i)) :
    HasSum (fun t => s.m (i,t) * f t) ((∫ t, f t ∂s.M i) / (4*π)) := by
  simpa only [m,cmass,div_mul_eq_mul_div,smul_eq_mul] using
    ((s.pure i).hasSum_integral h).div_const (4*π)

lemma summable_quick {f : Spot L → ℝ} (hf : 0 ≤ f) {T : Finset (Mode L)}
    (h : ∀ p, p.1 ∉ T → f p = 0)
    (q : ∀ i, Quick (fun t => f (i,t))) :
    Summable (fun p => s.m p * f p) := by
  refine (summable_prod_of_nonneg (fun p => mul_nonneg (s.m_pos _) (hf p))).mpr ⟨?_,?_⟩
  · intro i
    obtain ⟨g,hg,hg'⟩ := (q i).dominator (μ := s.M i)
    exact Summable.of_nonneg_of_le
      (fun t => mul_nonneg (s.m_pos _) (hf _))
      (fun t => mul_le_mul_of_nonneg_left (hg' t) (s.m_pos _))
      (s.hasSum_fiber hg).summable
  · apply summable_of_ne_finset_zero (s := T)
    intro i hi
    simp [fun t => h (i,t) hi]

end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
