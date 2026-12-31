module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceCap
public import OAI.NumberTheory.Langlands.EN.Metric
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.EmSees
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Ang.AngleEnergy
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Orthogonal
import OAI.NumberTheory.Langlands.CAT0Basic

/-! The angular apartment operations at any bank. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Analysis.Langlands.Square _root_.Filter MeasureTheory

namespace Bank

variable (B : Bank) [B.OK] (A : AL) {p q : Profile}

lemma translate_shade (hp : Reg p) (t : ℝ) :
    (B.shade A p).translate t = B.shade A (p + fun _ => t) := by
  have hq := hp.add (reg_const t)
  rw [← dist_eq_zero, ← sq_eq_zero_iff,
    ← Em.dist_state, Em.state_translate, dist_warm_sq, Em.dist_state,
    dist_shade _ hp hq, lon_shade _ hp, lon_shade _ hq]
  have he (x) : (p x - (p + (fun _ => t) : Profile) x)^2 = t^2 := by rw [Pi.add_apply]; ring
  simp_rw [he, Pi.add_apply]
  rw [integral_add (hp.integrable le_top) (integrable_const t)]
  simp only [integral_const,probReal_univ,one_smul]
  rw [show B.geo.rate A.lab = Real.log (Nat.card A) from B.physical A.lab]
  ring

lemma interp_shade (hp : Reg p) (hq : Reg q) {t} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interp (B.shade A p) (B.shade A q) t = B.shade A ((1-t) • p + t • q) := by
  have hr := (hp.const_smul (1-t)).add (hq.const_smul t)
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  refine le_antisymm ((dist_interp_sq_le _ _ _ ht ht').trans_eq ?_) (sq_nonneg _)
  rw [dist_shade _ hp hr, dist_shade _ hq hr, dist_shade _ hp hq]
  have e (x) : (p x - ((1-t) • p + t • q) x)^2 = t^2 * (p x - q x)^2 := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  have e' (x) : (q x - ((1-t) • p + t • q) x)^2 = (1-t)^2 * (p x - q x)^2 := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  simp_rw [e,e',integral_const_mul]
  ring

lemma interp_zero_shade (hp : Reg p) {t} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interp 0 (B.shade A p) t = B.shade A (t • p) := by
  have e := interp_shade B A (show Reg 0 from reg_const 0) hp ht ht'
  rw [show B.shade A 0 = 0 from (B.shade_const A 0).trans (by simp), smul_zero, zero_add] at e
  exact e

variable [EmMetricTheorem]

lemma shift_shade (hp : Reg p) (t : ℝ) :
    shift (B.shade A p) t = B.shade A (p + fun _ => t) :=
  B.translate_shade A hp t

lemma shade_sup (hp : Reg p) (hq : Reg q) :
    B.shade A (p ⊔ q) = B.shade A p ⊔ B.shade A q := by
  have r := hp.sup hq
  apply eq_sup_of_right_angle
    (B.shade_mono A hp r (.of_forall fun _ => le_sup_left))
    (B.shade_mono A hq r (.of_forall fun _ => le_sup_right))
  rw [dist_shade _ hp r, dist_shade _ hq r, dist_shade _ hp hq]
  exact Ang.D_sup _ hp hq

lemma shade_inf (hp : Reg p) (hq : Reg q) :
    B.shade A (p ⊓ q) = B.shade A p ⊓ B.shade A q := by
  have r := hp.inf hq
  apply eq_inf_of_right_angle
    (B.shade_mono A r hp (.of_forall fun _ => inf_le_left))
    (B.shade_mono A r hq (.of_forall fun _ => inf_le_right))
  rw [dist_shade _ hp r, dist_shade _ hq r, dist_shade _ hp hq]
  exact Ang.D_inf _ hp hq

end Bank

theorem shadeJoin [EmMetricTheorem] (B : Bank) [B.OK] : ShadeJoinAPI B where
  sees_sup hp hq h k := by
    rw [Bank.shade_sup _ _ hp hq]
    exact sees_sup_iff.mpr ⟨h,k⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.MT

