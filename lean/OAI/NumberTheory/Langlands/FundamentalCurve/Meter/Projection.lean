module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Stable
public import OAI.NumberTheory.Langlands.RatPSD.Lift

/-!
# Projection to stable height
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Meter

open Forms Shadow

/-- Help TC through the rebundling of the algebra. -/
instance {k L : Type} [Field k] [Ring L] [Algebra k L] [Points k]
    {R : CommAlgCat.{0} k} (m : Meter k L) (ρ : R →ₐ[k] L) :
    (m.q ρ).TurnInvariant :=
  inferInstanceAs (((Reading.fixed ρ).q m).TurnInvariant)

variable {k W : Type} [Field k] [Points k] {P : Pool W}
  {R : CommAlgCat.{0} k} (d : Model k P) (m : Meter k d.R)

/-- Contraction to stable height. -/
def proj (ρ : R →ₐ[k] d.R) : (m.q ρ).H →L[ℝ] m.St d :=
  (m.q ρ).lift (m.v d ρ)

namespace Rational

variable {m} [m.HasSt d] {ρ : R →ₐ[k] d.R} (hr : m.Rational ρ)

include hr

lemma norm_v_le_one_mul (p : Phi R) : ‖m.v d ρ p‖ ≤ 1 * (m.q ρ).norm p := by
  rw [one_mul]
  exact Real.le_sqrt_of_sq_le (hr.v_le d p)

lemma proj_of (p : Phi R) :
    m.proj d ρ ((m.q ρ).of p) = m.v d ρ p :=
  (m.q ρ).lift_of (hr.norm_v_le_one_mul d) p

lemma norm_proj_apply_le (x : (m.q ρ).H) : ‖m.proj d ρ x‖ ≤ ‖x‖ :=
  ((m.q ρ).lift_apply_le (hr.norm_v_le_one_mul d) x).trans_eq (one_mul _)

lemma norm_proj_le : ‖m.proj d ρ‖ ≤ 1 :=
  (m.q ρ).norm_lift_le zero_le_one (hr.norm_v_le_one_mul d)

lemma proj_I (x : (m.q ρ).H) :
    m.proj d ρ (Complex.I • x) = Complex.I • m.proj d ρ x := by
  induction x using (m.q ρ).denseRange_of.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih p =>
    rw [← RatPSD.of_turn, hr.proj_of, hr.proj_of]
    exact hr.v_i _ _

lemma proj_smul (z : ℂ) (x : (m.q ρ).H) :
    m.proj d ρ (z • x) = z • m.proj d ρ x := by
  rw [← Complex.re_add_im z, add_smul, add_smul, map_add, mul_smul, mul_smul]
  simp [hr.proj_I]

/-- Projection as a complex contraction. -/
def projC : (m.q ρ).H →L[ℂ] m.St d :=
  { m.proj d ρ with map_smul' := hr.proj_smul d }

@[simp] lemma projC_apply (x : (m.q ρ).H) :
    hr.projC d x = m.proj d ρ x := rfl
