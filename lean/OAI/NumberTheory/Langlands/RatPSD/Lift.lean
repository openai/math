module

public import OAI.NumberTheory.Langlands.RatPSDBasic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Extending bounded maps through the Hilbert completion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RatPSD

variable {E : Type*} [AddCommGroup E] [Module ℚ E] [Quarter E] (q : RatPSD E)

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : Type*} [FunLike A E F] [AddMonoidHomClass A E F]

open Classical in
/-- Continuous real linear extension if the input additive map is bounded
for the seminorm (with target complete). -/
def lift (f : A) : q.H →L[ℝ] F :=
  if h : ∃ g : q.H →L[ℝ] F, ∀ x, g (q.of x) = f x then h.choose else 0

variable [CompleteSpace F] {C : ℝ}

lemma lift_of {f : A} (hf : ∀ x, ‖f x‖ ≤ C * q.norm x) :
    ∀ x, q.lift f (q.of x) = f x := by
  unfold lift
  split
  next h => exact h.choose_spec
  next h =>
    let := NormedSpace.restrictScalars ℚ ℝ F
    let f' : E →ₗ[ℚ] F :=
      { (f : E →+ F) with map_smul' := map_rat_smul f }
    let g := f'.extendOfNorm q.of
    exfalso
    refine h ⟨{ g with map_smul' := map_real_smul g g.continuous }, ?_⟩
    change ∀ x, g (q.of x) = f' x
    exact LinearMap.extendOfNorm_eq (f := f') q.denseRange_of ⟨C, fun x => by
      rw [norm_of]; exact hf _⟩

lemma lift_apply_le {f : A} (hf : ∀ x, ‖f x‖ ≤ C * q.norm x) (x : q.H) :
    ‖q.lift f x‖ ≤ C * ‖x‖ := by
  induction x using q.denseRange_of.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a => rw [lift_of q hf, norm_of]; exact hf _

lemma norm_lift_le {f : A} (hC : 0 ≤ C) (hf : ∀ x, ‖f x‖ ≤ C * q.norm x) :
    ‖q.lift f‖ ≤ C := (q.lift f).opNorm_le_bound hC (lift_apply_le q hf)

end

variable {F : Type*} [AddCommGroup F] [Module ℚ F] [Quarter F] (p : RatPSD F)

/-- Action induced by a bounded map. -/
def map (f : E →ₗ[ℚ] F) : q.H →L[ℝ] p.H := q.lift (p.of.comp f)

lemma map_of {C : ℝ} {f : E →ₗ[ℚ] F} (hf : ∀ x, p.norm (f x) ≤ C * q.norm x) :
    ∀ x, q.map p f (q.of x) = p.of (f x) :=
  q.lift_of (f := p.of.comp f) (C := C) (fun x => by rw [LinearMap.comp_apply, norm_of]; exact hf _)

lemma norm_map_le {C : ℝ} {f : E →ₗ[ℚ] F} (hC : 0 ≤ C)
    (hf : ∀ x, p.norm (f x) ≤ C * q.norm x) :
    ‖q.map p f‖ ≤ C :=
  q.norm_lift_le hC (fun x => by rw [LinearMap.comp_apply, norm_of]; exact hf _)

end OAI.NumberTheory.Langlands.RatPSD
