module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Sleeve
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Pair
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.StripeValue

/-!
# Two-pool gap: sector vs grade
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open CategoryTheory.Langlands


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C]

namespace Sleeve

variable {X : C} (l : Sleeve S X)

/-- Moment difference (normalized to carrier rank 1). -/
def gap (A B : M.Sq l.s.slot) :=
  (∑ i, l.plate i * (M.eval (l.s.mean i) A * M.eval (l.s.mean i) B)) -
    ∑ i, l.prob i * (M.eval (l.slope i) A * M.eval (l.slope i) B)

lemma gap_smul (a b : ℝ) (A B : M.Sq l.s.slot) :
    l.gap (a • A) (b • B) = (a*b) * l.gap A B := by
  simp only [gap, map_smul, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1 <;> (apply Finset.sum_congr rfl; intros; ring)

lemma pay (i) : l.F.mass i • l.slope i = l.s.g (l.F.hi i) - l.s.g (l.F.lo i) := by
  rcases (l.F.le i).eq_or_lt with e|e
  · rw [slope, e, sub_self, smul_zero, smul_zero]
  exact smul_inv_smul₀ (l.F.mass_pos.mpr e).ne' _

lemma eval_pay (i Y) :
    l.F.mass i * M.eval (l.slope i) Y = l.d Y (l.F.hi i) - l.d Y (l.F.lo i) := by
  simpa only [M.smul_eval, LinearMap.smul_apply, smul_eq_mul, M.sub_eval,
    LinearMap.sub_apply, d] using congrArg (fun x => M.eval x Y) (l.pay i)

section
variable [Abel N] [Measured N] (L : S.Laws)
include L

lemma slope_avg (Y) :
    ∑ i, l.prob i * M.eval (l.slope i) Y = M.eval l.mean Y := by
  simp_rw [prob, div_mul_eq_mul_div, l.eval_pay, ← Finset.sum_div]
  rw [l.F.sum_sub]
  rw [mean, M.smul_eval, LinearMap.smul_apply, smul_eq_mul]
  simp [d, Sheet.g, L.g_bot, div_eq_inv_mul]

end

variable [LengthComplete C]
namespace Valid
variable {l : Sleeve S X} (h : l.Valid)
include h

lemma lo (i) : l.s.reg (l.F.lo i) := h.regular _
lemma hi (i) : l.s.reg (l.F.hi i) := h.regular _

lemma prob_nn (i) : 0 ≤ l.prob i := div_nonneg (l.F.mass_nonneg i) h.pos.le
lemma plate_nn (i) : 0 ≤ l.plate i := div_nonneg (rk_nonneg _) h.pos.le

lemma sum_prob : ∑ i, l.prob i = 1 := by
  unfold prob
  rw [← Finset.sum_div, l.F.sum_mass, Sb.rk_top, div_self h.pos.ne']

lemma sum_plate [TensorExact C] : ∑ i, l.plate i = 1 := by
  unfold plate
  rw [← Finset.sum_div, h.sheet.sum_sector, div_self h.pos.ne']

variable [Abel N] [Measured N] (L : S.Laws)
include L

lemma herm (i) : (l.slope i).IsHermitian :=
  ((L.herm (h.hi i)).sub (L.herm (h.lo i))).smul (star_trivial _)

variable [TensorExact C]

lemma sector_avg (Y) :
    ∑ i, l.plate i * M.eval (l.s.mean i) Y = M.eval l.mean Y := by
  rw [mean, h.sheet.formula L, Finset.smul_sum, M.sum_eval, LinearMap.sum_apply]
  simp [plate, M.smul_eval, div_eq_inv_mul, mul_assoc]

end Valid
end Sleeve

lemma moment_add {ι : Type} [Fintype ι] (p : ι → ℝ) (hp : ∑ i, p i = 1)
    (a b) (u v : ι → ℝ) :
    ∑ i, p i * ((u i + a) * (v i + b)) =
    (∑ i, p i * (u i * v i)) + (∑ i, p i * u i)*b + a*(∑ i, p i * v i) + a*b := by
  calc
  _ = ∑ i, (p i * (u i * v i) + p i * u i * b + a * (p i * v i) + p i * (a*b)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  _ = _ := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, hp, one_mul, ← Finset.mul_sum]

namespace Sleeve.Valid

variable [LengthComplete C] [Abel N] [Measured N] [TensorExact C]
variable {X : C} {l : Sleeve S X}

lemma gap_add (h : l.Valid) (L : S.Laws) (A B) (a b) : l.gap A B =
    (∑ i, l.plate i * ((M.eval (l.s.mean i) A + a) * (M.eval (l.s.mean i) B + b))) -
     ∑ i, l.prob i * ((M.eval (l.slope i) A + a) * (M.eval (l.slope i) B + b)) := by
  rw [moment_add _ h.sum_plate a b (fun i => M.eval (l.s.mean i) A) (fun i => M.eval (l.s.mean i) B),
    moment_add _ h.sum_prob a b (fun i => M.eval (l.slope i) A) (fun i => M.eval (l.slope i) B),
    h.sector_avg L, h.sector_avg L, l.slope_avg L, l.slope_avg L, gap]
  ring

end Sleeve.Valid

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
