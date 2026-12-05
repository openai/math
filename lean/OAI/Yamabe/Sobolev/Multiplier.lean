module

public import OAI.Yamabe.Sobolev.ModeDerivatives

namespace OAI

/-! # Diagonal Hartley Fourier multipliers -/

public noncomputable section

namespace Yamabe.Sobolev.Modes

variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s t : ℝ}

lemma le_frequencyWeight_sub_iff {x C : ℝ} {n : ι → ℤ} :
    x ≤ C * frequencyWeight (s - t) n ↔ frequencyWeight t n * x ≤ C * frequencyWeight s n := by
  rw [← mul_le_mul_iff_right₀ (frequencyWeight_pos t n), mul_left_comm _ C, ← frequencyWeight_add, add_sub_cancel]

section diag
variable (σ : (ι → ℤ) → E →L[ℝ] F)

private lemma est {C : ℝ} (h : ∀ n, ‖σ n‖ ≤ C * frequencyWeight (s - t) n)
    (a : Modes ι E s) (n : ι → ℤ) :
    frequencyWeight t n * ‖σ n (a.coef n)‖ ≤ C * (frequencyWeight s n * ‖a.coef n‖) := by
  refine (mul_le_mul_of_nonneg_left ((σ n).le_opNorm _) (frequencyWeight_pos _ _).le).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_frequencyWeight_sub_iff.mp (h n)) (norm_nonneg _)

private lemma est_nonneg {C : ℝ} (h : ∀ n, ‖σ n‖ ≤ C * frequencyWeight (s - t) n) :
    0 ≤ C := by
  simpa using (norm_nonneg _).trans (h 0)

def diag (h : ∃ C : ℝ, ∀ n, ‖σ n‖ ≤ C * frequencyWeight (s - t) n) :
    Modes ι E s →L[ℝ] Modes ι F t :=
  LinearMap.mkContinuous
    ⟨⟨fun a => ⟨_, a.mem.of_le _ (est σ h.choose_spec a)⟩,
      fun _ _ => Modes.ext <| funext fun _ => map_add _ _ _⟩,
      fun _ _ => Modes.ext <| funext fun _ => map_smul _ _ _⟩
    h.choose (fun a => norm_le_of_weighted_coef_le a _ (est_nonneg σ h.choose_spec)
      (est σ h.choose_spec a))

@[simp] lemma coef_diag (h : ∃ C : ℝ, ∀ n, ‖σ n‖ ≤ C * frequencyWeight (s - t) n) (a : Modes ι E s) :
    (diag σ (s := s) (t := t) h a).coef = fun n => σ n (a.coef n) := by rfl

lemma norm_diag_le {C : ℝ} (h : ∀ n, ‖σ n‖ ≤ C * frequencyWeight (s - t) n) :
    ‖diag (s := s) (t := t) σ ⟨C, h⟩‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ (est_nonneg σ h) fun a =>
    norm_le_of_weighted_coef_le a _ (est_nonneg σ h) (est σ h a)

end diag

section diagS
variable (σ : (ι → ℤ) → ℝ)

def diagS (h : ∃ C : ℝ, ∀ n, |σ n| ≤ C * frequencyWeight (s - t) n) :
    Modes ι E s →L[ℝ] Modes ι E t :=
  byScalar σ (by simpa only [le_frequencyWeight_sub_iff] using h)

@[simp] lemma coef_diagS (h : ∃ C : ℝ, ∀ n, |σ n| ≤ C * frequencyWeight (s - t) n) (a : Modes ι E s) :
    (diagS σ (t := t) h a).coef = fun n => σ n • a.coef n := coef_byScalar _ _ _

lemma norm_diagS_le {C : ℝ} (h : ∀ n, |σ n| ≤ C * frequencyWeight (s - t) n) :
    ‖diagS (E := E) (s := s) (t := t) σ ⟨C, h⟩‖ ≤ C :=
  norm_byScalar_le σ fun n => le_frequencyWeight_sub_iff.mp (h n)

end diagS

def shift (s t : ℝ) : Modes ι E s ≃ₗᵢ[ℝ] Modes ι E t :=
  weighted.trans weighted.symm

@[simp] lemma coef_shift (s t : ℝ) (a : Modes ι E s) :
    (shift s t a).coef = fun n => frequencyWeight (s - t) n • a.coef n := by
  funext n
  apply smul_right_injective _ (frequencyWeight_pos t n).ne'
  dsimp only
  rw [smul_smul, ← frequencyWeight_add, add_sub_cancel, ← weighted_apply, ← weighted_apply,
    shift, LinearIsometryEquiv.trans_apply, weighted.apply_symm_apply]

@[simp] lemma shift_symm :
    (shift (ι := ι) (E := E) s t).symm = shift t s := by rfl

end Yamabe.Sobolev.Modes

end

end OAI
