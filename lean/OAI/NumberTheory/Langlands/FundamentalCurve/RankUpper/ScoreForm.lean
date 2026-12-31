module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.Touch
import OAI.NumberTheory.Langlands.ED.Width.WidthPolar
import OAI.NumberTheory.Langlands.ED.WidthReal

/-! # Complex bilinear score form -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper

open ED Matrix
open scoped ComplexOrder ComplexConjugate

variable {ι : Type} [Fintype ι]

abbrev Sq (ι : Type) := Matrix (ι × Fin 2) (ι × Fin 2) ℂ

variable (G : Matrix ι ι ℂ)

/-- Complexified score entries. -/
def ch (i j : Fin 2) : Sq ι →ₗ[ℂ] ℂ where
  toFun W := ∑ u, ∑ v, G u v * W (u,i) (v,j)
  map_add' X Y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a X := by simp [Finset.mul_sum, mul_left_comm a]

def off : Sq ι →ₗ[ℂ] ℂ := (2:ℂ)⁻¹ • (ch G 0 1 + ch G 1 0)

/-- Hessian of the cost. -/
def H (β : ℝ) : Sq ι →ₗ[ℂ] Sq ι →ₗ[ℂ] ℂ where
  toFun V := ch G 0 0 V • ch G 1 1 + ch G 1 1 V • ch G 0 0 -
    (2 * β * off G V) • off G
  map_add' U V := by ext; simp; ring
  map_smul' a U := by ext; simp; ring

theorem H_apply (β : ℝ) (V W) :
    H G β V W = ch G 0 0 V * ch G 1 1 W + ch G 1 1 V * ch G 0 0 W -
      2 * β * off G V * off G W := rfl

theorem H_symm (β : ℝ) (V W) : H G β V W = H G β W V := by rw [H_apply,H_apply]; ring

def col (i : Fin 2) (w : ι × Fin 2 → ℂ) : ι → ℂ := fun j => w (j,i)

theorem ch_dir (i j : Fin 2) (w w') :
    ch G i j (dir w w') = star (col i w') ⬝ᵥ G *ᵥ col j w := by
  simp [ch, col, dir_apply, dotProduct, mulVec, Finset.mul_sum, mul_left_comm]


variable {x y b : Width (ι × Fin 2) →ₗ[ℚ] ℝ} {G : Matrix ι ι ℂ}

theorem Scores.eval (h : Scores x y b G) (W) :
    ch G 0 0 W.mat = x W ∧ ch G 1 1 W.mat = y W ∧ off G W.mat = b W := by
  have hs (u v : ι → ℂ) : conj (star u ⬝ᵥ G *ᵥ v) = star v ⬝ᵥ G *ᵥ u := by
    rw [starRingEnd_apply, ← star_dotProduct, star_mulVec,
      h.psd.isHermitian.eq, dotProduct_mulVec]
  have hw : W ∈ AddSubgroup.closure (Set.range Width.sq) := by rw [Width.closure_sq]; trivial
  induction hw using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨w,rfl⟩ := hw
    have e := h.val (fun i => w (i,0)) (fun i => w (i,1))
    dsimp only at e
    rw [show bothRow _ _ = w from ?_] at e
    · simp only [Width.mat_sq, off, LinearMap.smul_apply, LinearMap.add_apply, ch_dir, e.1,
        e.2.1, e.2.2, Complex.re_eq_add_conj, hs, smul_eq_mul]
      unfold Function.comp col
      exact ⟨by ring, by ring, by ring⟩
    · funext ⟨i,j⟩; fin_cases j <;> rfl
  | zero => simp
  | add x y _ _ ih jh => simp [ih,jh]
  | neg x _ ih => simp [ih]


theorem Scores.cost (h : Scores x y b G) (W) (β : ℝ) :
    H G β W.mat W.mat = 2 * (RankUpper.cost β x y b W : ℝ) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.eval W
  rw [H_apply,h₁,h₂,h₃,RankUpper.cost]
  push_cast
  ring

theorem continuous_H_diag (G : Matrix ι ι ℂ) (β : ℝ) :
    Continuous fun W => H G β W W := by
  simp_rw [H_apply]
  have h (l : Sq ι →ₗ[ℂ] ℂ) : Continuous l := l.continuous_of_finiteDimensional
  exact (((h _).mul (h _)).add ((h _).mul (h _))).sub
    ((continuous_const.mul (h _)).mul (h _))

theorem Scores.contact {P : Sq ι → ℂ} (h : Scores x y b G) (hp : Poly P) (h0 : P 0 = 0)
    {β} (hle : ∀ W, P W.mat ≤ RankUpper.cost β x y b W) :
    FormPSD (H G β - hp.hess 0) := by
  refine RankUpper.contact hp h0 _ (H_symm G β) ?_
  intro W hw
  suffices hh : ∀ V : Width (ι × Fin 2) ℂ, 2 * P V.val ≤ H G β V.val V.val from hh ⟨W,hw⟩
  intro V
  refine Width.denseRange_complex.induction_on V (isClosed_le
    (continuous_const.mul (hp.continuous.comp continuous_subtype_val))
    ((continuous_H_diag ..).comp continuous_subtype_val)) (fun U => ?_)
  exact (mul_le_mul_of_nonneg_left (hle U) zero_le_two).trans_eq (h.cost U β).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper
