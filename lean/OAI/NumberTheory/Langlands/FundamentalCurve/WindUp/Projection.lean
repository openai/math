module

public import OAI.NumberTheory.Langlands.QuatStr.Rank
public import OAI.NumberTheory.Langlands.Schatten.Basic
import OAI.NumberTheory.Langlands.Schatten.Columns

/-! # Orthogonality and cost on finite blocks -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WindUp

open InnerProductSpace Schatten

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Q : QuatStr E)

lemma gram4 (x y a b : E) :
    4 * ⟪b, Q.proj (rankOne ℝ y x) a⟫_ℝ =
      (⟪a, x⟫_ℂ * star ⟪b, y⟫_ℂ + ⟪Q.J x, a⟫_ℂ * star ⟪Q.J y, b⟫_ℂ).re := by
  rw [Q.proj_rankOne_complex, real_inner_smul_right]
  change 4 * (_ * (⟪b, _⟫_ℂ).re) = _
  rw [inner_add_right, inner_smul_right, inner_smul_right,
    ← inner_conj_symm x a, ← inner_conj_symm b (Q.J y)]
  simp only [Complex.add_re, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

variable {ι : Type*} [Fintype ι] [CompleteSpace E]

private lemma peak (x y : E) :
    ∃ P : HS ℝ E E,
      P.val = Q.proj (rankOne ℝ y x) ∧
      ∀ C : HS ℝ E E, Q.Commutes C.val → ⟪P,C⟫_ℝ = ⟪HS.rankOne ℝ y x,C⟫_ℝ := by
  refine ⟨(4:ℝ)⁻¹ • ∑ q, HS.rankOne ℝ (Q.act q y) (Q.act q x), ?_, ?_⟩
  · rw [← HS.valL_apply, map_smul, map_sum, Q.proj_rankOne_sum]
    rfl
  · intro C hC
    rw [real_inner_smul_left, sum_inner]
    simp only [HS.inner_rankOne_left, hC _ _, LinearIsometryEquiv.inner_map_map]
    rw [Q4.sum]
    ring

private lemma py (B P C : HS ℝ E E)
    (p : ⟪P,P⟫_ℝ = ⟪B,P⟫_ℝ) (c : ⟪P,C⟫_ℝ = ⟪B,C⟫_ℝ) :
    hsNorm (B.val - C.val)^2 =
      hsNorm (B.val - P.val)^2 + hsNorm (P.val - C.val)^2 := by
  change ‖B - C‖^2 = ‖B - P‖^2 + ‖P - C‖^2
  rw [real_inner_self_eq_norm_sq] at p
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, p, c]
  ring

theorem projection4 (x y : ι → E) :
    let B := ∑ i, rankOne ℝ (y i) (x i)
    (IsHS B ∧ IsHS (Q.proj B) ∧ Q.Commutes (Q.proj B) ∧
      ∀ C, IsHS C → Q.Commutes C →
        hsNorm (B - C)^2 = hsNorm (B - Q.proj B)^2 + hsNorm (Q.proj B - C)^2) ∧
    4 * hsNorm (Q.proj B)^2 =
      ∑ i, ∑ j,
        (⟪x j, x i⟫_ℂ * star ⟪y j, y i⟫_ℂ +
          ⟪Q.J (x i), x j⟫_ℂ * star ⟪Q.J (y i), y j⟫_ℂ).re := by
  intro B
  let H := ∑ i, HS.rankOne ℝ (y i) (x i)
  choose p val ort using fun i => peak Q (x i) (y i)
  let P := ∑ i, p i
  have h : H.val = B := by rw [← HS.valL_apply, map_sum]; rfl
  have v : P.val = Q.proj B := by
    rw [← HS.valL_apply]
    simp only [P,B,map_sum, HS.valL_apply,val]
  have co : Q.Commutes P.val := v.symm ▸ Q.commutes_proj B
  have eq (C : HS ℝ E E) (c : Q.Commutes C.val) : ⟪P,C⟫_ℝ = ⟪H,C⟫_ℝ := by
    simp only [P,H,sum_inner, fun i => ort i C c]
  rw [← v, ← h]
  refine ⟨⟨HS.isHS _, HS.isHS _, co,
    fun C s c => py H P s.toHS (eq _ co) (eq _ c)⟩, ?_⟩
  rw [HS.hsNorm_val, ← real_inner_self_eq_norm_sq, eq _ co]
  simp only [P,H,inner_sum, sum_inner, HS.inner_rankOne_left, val, Finset.mul_sum, gram4]

end OAI.NumberTheory.Langlands.FundamentalCurve.WindUp
