module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bank.Laws
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceCap

/-! Squared angular-profile distance. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.Ang

open MeasureTheory Analysis.Langlands.Square Filter

def D (w : ℝ) (p q : Profile) : ℝ :=
  w * ∫ x, (p x - q x)^2 ∂ω

def half (p q : Profile) : Profile := (1/2:ℝ) • (p + q)

variable (w : ℝ) {p q r : Profile}

lemma tap_half (hp : IsTap p) (hq : IsTap q) : IsTap (half p q) :=
  (hp.add hq).smul (by norm_num)

lemma reg_half (hp : Reg p) (hq : Reg q) : Reg (half p q) :=
  (hp.add hq).const_smul _

lemma half_inf (p q r : Profile) : half (p ⊓ q) r = half p r ⊓ half q r := by
  unfold half
  rw [inf_add]
  ext x
  exact mul_min_of_nonneg _ _ (show 0 ≤ (1/2:ℝ) by norm_num)

lemma sq_int (hp : Reg p) (hq : Reg q) :
    Integrable (fun x => (p x - q x)^2) ω :=
  integrable_square (hp.sub hq)

private lemma sq_sub_comm (x y : ℝ) : (x-y)^2 = (y-x)^2 := by ring

lemma D_comm (p q) : D w p q = D w q p := by
  simp only [D, sq_sub_comm]

lemma D_of_eq (h : p =ᵐ[ω] q) : D w p q = 0 := by
  simp [D, integral_congr_ae (show (fun x => (p x - q x)^2) =ᵐ[ω] (fun _ => 0)
    from h.mono fun x hx => by simp [hx])]

lemma D_self (p) : D w p p = 0 := D_of_eq w .rfl

lemma D_zip (hp : Reg p) (hq : Reg q) (hr : Reg r) :
    D w (p ⊔ q) r + D w (p ⊓ q) r = D w p r + D w q r := by
  unfold D
  rw [← mul_add, ← mul_add,
    ← integral_add (sq_int (hp.sup hq) hr) (sq_int (hp.inf hq) hr),
    ← integral_add (sq_int hp hr) (sq_int hq hr)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  rcases le_total (p x) (q x) with h|h
  · simp [h,add_comm]
  · simp [h]

private lemma d_sort (p q : Profile) : D w (p ⊔ q) (p ⊓ q) = D w p q := by
  unfold D
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  rcases le_total (p x) (q x) with h|h
  · simp [h,sq_sub_comm]
  · simp [h]

lemma D_sup (hp : Reg p) (hq : Reg q) :
    D w p (p ⊔ q) + D w q (p ⊔ q) = D w p q := by
  rw [← D_zip w hp hq (hp.sup hq), D_self, zero_add, D_comm, d_sort]

lemma D_inf (hp : Reg p) (hq : Reg q) :
    D w p (p ⊓ q) + D w q (p ⊓ q) = D w p q := by
  rw [← D_zip w hp hq (hp.inf hq), D_self, add_zero, d_sort]

lemma D_half (hp : Reg p) (hq : Reg q) (hr : Reg r) :
    D w p r + D w q r = 2 * D w (half p q) r + D w p q / 2 := by
  unfold D
  rw [← mul_add, mul_left_comm 2 w, mul_div_assoc, ← mul_add]
  congr 1
  rw [← integral_add (sq_int hp hr) (sq_int hq hr), ← integral_div, ← integral_const_mul,
    ← integral_add ((sq_int (reg_half hp hq) hr).const_mul _) ((sq_int hp hq).div_const _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [half,Pi.smul_apply,Pi.add_apply, smul_eq_mul]
  ring

lemma D_anchor (hp : Reg p) (t : ℝ) :
    D w p (fun _ => t) = D w p (fun _ => 0) - 2 * t * (w * ∫ x, p x ∂ω) + w * t^2 := by
  unfold D
  rw [mul_left_comm (2 * t) w, ← mul_sub, ← mul_add]
  congr 1
  conv_rhs => rhs; rw [show t^2 = ∫ _x : Angle, t^2 ∂ω by simp]
  rw [← integral_const_mul, ← integral_sub (sq_int hp (reg_const _))
    ((hp.integrable le_top).const_mul _),
    ← integral_add ((sq_int hp (reg_const _)).sub' ((hp.integrable le_top).const_mul _))
      (integrable_const _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  ring

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.Ang

