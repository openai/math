module

public import OAI.NumberTheory.Langlands.UDual.FourierPoly
import OAI.GroupTheory.Langlands.FourierTrig
import OAI.NumberTheory.Langlands.FourierNorm
import OAI.NumberTheory.Langlands.UDual.Schur

/-!
# Pullback of compact Fourier coefficients
-/

public section

noncomputable section

open Function MeasureTheory
open scoped OAI.Analysis.Langlands.Frobenius

namespace OAI.NumberTheory.Langlands.UDual

open GroupTheory.Langlands MeasureTheory.Langlands

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

lemma dim_eq_of_char_comp {X : UDual G} {Y : UDual H} {p : G →ₜ* H}
    (h : ∀ g, X.char g = Y.char (p g)) :
    X.dim = Y.dim := by
  have h1 := h 1
  rw [map_one, char, char, X.urep.char_one, Y.urep.char_one] at h1
  exact_mod_cast h1

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Map of coefficient matrices by pulling back their trigonometric polynomials.
An isometry if `p` is surjective and `X` is the pullback of `Y`. -/
@[expose] def pullMat (X : UDual G) (Y : UDual H) (p : G →ₜ* H) : Y.Mat →L[ℂ] X.Mat :=
  X.fourierCLM.comp ((ContinuousMap.compCLM ℂ ℂ (⟨p, p.continuous⟩ : C(G, H))).comp Y.polyCLM)

lemma pullMat_apply (X : UDual G) (Y : UDual H) (p : G →ₜ* H) (A : Y.Mat) :
    X.pullMat Y p A = X.fourier (fun g => Y.poly A (p g)) := rfl

variable [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
  {p : G →ₜ* H} (hp : Surjective p)
include hp

private lemma integral_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : H → E} (hf : AEStronglyMeasurable f (haarProb H)) :
    ∫ g, f (p g) ∂haarProb G = ∫ h, f h ∂haarProb H := by
  rw [← (haarProb_preserving p hp).map_eq] at hf ⊢
  rw [integral_map (map_continuous p).measurable.aemeasurable hf]

section matching

variable {X : UDual G} {Y : UDual H} (hc : ∀ g, X.char g = Y.char (p g))
include hc

lemma proj_comp {f : H → ℂ} (hf : Integrable f (haarProb H)) (x : G) :
    X.proj (fun g => f (p g)) x = Y.proj f (p x) := by
  have hi : Integrable (fun g => f (p g)) (haarProb G) :=
    (haarProb_preserving p hp).integrable_comp_of_integrable hf
  rw [X.proj_apply hi, Y.proj_apply hf, dim_eq_of_char_comp hc]
  simp only [hc, map_mul, map_inv]
  refine congrArg (_ * ·) (integral_comp hp (f := fun h => f h * Y.char (h⁻¹ * p x)) ?_)
  exact hf.aestronglyMeasurable.mul
    (Y.urep.continuous_char.comp (continuous_inv.mul continuous_const)).aestronglyMeasurable

lemma poly_pullMat (A : Y.Mat) (g : G) :
    X.poly (X.pullMat Y p A) g = Y.poly A (p g) := by
  have h := proj_comp hp hc (integrable_haarProb_continuous (Y.poly A).continuous) g
  rw [proj_poly] at h
  exact h

lemma norm_pullMat (A : Y.Mat) :
    ‖X.pullMat Y p A‖ = ‖A‖ := by
  have hd : (X.dim : ℝ) ≠ 0 := by exact_mod_cast X.dim_pos.ne'
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply mul_left_cancel₀ hd
  rw [← X.integral_norm_sq_poly, dim_eq_of_char_comp hc, ← Y.integral_norm_sq_poly]
  simp only [poly_pullMat hp hc]
  exact integral_comp hp ((Y.poly A).continuous.norm.pow 2).aestronglyMeasurable

lemma fourier_comp {f : H → ℂ} (hf : Integrable f (haarProb H)) :
    X.fourier (fun g => f (p g)) = X.pullMat Y p (Y.fourier f) := by
  apply X.poly_injective
  ext g
  rw [poly_pullMat hp hc]
  exact proj_comp hp hc hf g

end matching

/-- Vanishing outside the pulled back modes. -/
lemma fourier_comp_eq_zero [T2Space H] {X : UDual G}
    (hc : ∀ Y : UDual H, ∃ Z ≠ X, ∀ g, (Z : UDual G).char g = Y.char (p g))
    {f : H → ℂ} (hf : Integrable f (haarProb H)) :
    X.fourier (fun g => f (p g)) = 0 := by
  let F := fun g => f (p g)
  have hi : Integrable F (haarProb G) :=
    (haarProb_preserving p hp).integrable_comp_of_integrable hf
  have hfac : FactorsThrough (X.proj F) p.toContinuousMap := by
    intro a b hab
    change p a = p b at hab
    have e : (fun x => F (a * x)) = (fun x => F (b * x)) := by
      funext; simp only [F, map_mul, hab]
    have h := X.proj_mul_left hi a 1
    rw [e, X.proj_mul_left hi, mul_one, mul_one] at h
    exact h.symm
  have hq : Topology.IsQuotientMap p.toContinuousMap :=
    p.continuous.isClosedMap.isQuotientMap p.continuous hp
  let u := hq.lift (X.proj F) hfac
  have e (g : G) : u (p g) = X.proj F g :=
    DFunLike.congr_fun (hq.lift_comp _ hfac) g
  have hu : u = 0 := by
    apply eq_zero_of_fourier_eq_zero
    intro Y
    obtain ⟨Z, hne, hz⟩ := hc Y
    apply norm_eq_zero.mp
    rw [← norm_pullMat hp hz, ← fourier_comp hp hz (integrable_haarProb_continuous u.continuous),
      show (fun g => u (p g)) = ⇑(X.proj F) from funext e, Z.fourier_proj_ne hne, norm_zero]
  apply X.proj_eq_zero.mp
  ext g
  change X.proj F g = 0
  rw [← e g, hu]
  rfl

end OAI.NumberTheory.Langlands.UDual
