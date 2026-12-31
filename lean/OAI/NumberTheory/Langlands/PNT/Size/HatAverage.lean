module

public import OAI.NumberTheory.Langlands.PNT.Hat
public import OAI.NumberTheory.Langlands.PNT.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The trapezoid as an average of step cutoffs. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT.Size
open Real Set MeasureTheory
variable {ι E : Type} [NormedAddCommGroup E] (S : Size ι) (w : ι → E) {a b : ℝ}

def partialSum (t : ℝ) : E := ∑ i ∈ S.through (exp t), w i

lemma mem_through_exp {i : ι} {t : ℝ} :
    i ∈ S.through (exp t) ↔ S.L i ≤ t := by
  rw [S.mem_through, ← S.exp_L, exp_le_exp]

lemma half_lt_L (i : ι) : 1/2 < S.L i := by
  have : exp (1/2) ^ 2 < (2:ℝ)^2 := by
    rw [sq, ← exp_add, add_halves]; linarith [exp_one_lt_three]
  rw [← exp_lt_exp, S.exp_L]
  exact (lt_of_pow_lt_pow_left₀ 2 (by norm_num) this).trans_le (by exact_mod_cast S.two_le i)

lemma theta_small [SMul ℝ E] (ha : a ≤ 1/2) : S.theta w (exp a) = 0 := by
  unfold theta
  exact Finset.sum_eq_zero fun i hi => False.elim <|
    (S.half_lt_L i).not_ge ((S.mem_through_exp.mp hi).trans ha)

private lemma eq (hle : a ≤ b) :
    S.partialSum w a = ∑ i ∈ S.through (exp b), (Ici (S.L i)).indicator (fun _ => w i) a := by
  classical
  have he : S.through (exp a) = (S.through (exp b)).filter fun i => S.L i ≤ a := by
    ext i
    rw [Finset.mem_filter, S.mem_through_exp, S.mem_through_exp]
    exact (and_iff_right_of_imp fun h => h.trans hle).symm
  rw [partialSum, he, Finset.sum_filter]
  simp only [Set.indicator, mem_Ici]

private lemma ii (x : ℝ) (v : E) :
    IntervalIntegrable ((Ici x).indicator (fun _ => v)) volume a b := by
  have h : IntervalIntegrable (fun _ => v) volume a b := intervalIntegrable_const
  exact ⟨h.1.indicator measurableSet_Ici, h.2.indicator measurableSet_Ici⟩

lemma intervalIntegrable_partialSum (hle : a ≤ b) :
    IntervalIntegrable (S.partialSum w) volume a b := by
  refine IntervalIntegrable.congr ?_ (IntervalIntegrable.sum (S.through (exp b))
    (fun i _ => ii (S.L i) (w i)))
  rw [uIoc_of_le hle]
  intro u hu
  rw [Finset.sum_apply, S.eq _ hu.2]

lemma intervalIntegrable_theta [SMul ℝ E] (hle : a ≤ b) :
    IntervalIntegrable (fun u => S.theta w (exp u)) volume a b :=
  S.intervalIntegrable_partialSum _ hle

variable [NormedSpace ℝ E] [CompleteSpace E]

private lemma weight_eq (H : Hat) {x : ℝ} (hx : 1/2 ≤ x) (xt : x ≤ H.t) (v : E) :
    ∫ u in H.s..H.t, (Ici x).indicator (fun _ => v) u =
      (H.t-H.s) • H.f x • v := by
  rw [intervalIntegral.integral_of_le H.lt.le, setIntegral_indicator measurableSet_Ici,
    smul_smul]
  rcases le_or_gt x H.s with h | h
  · rw [inter_eq_self_of_subset_left (show Ioc H.s H.t ⊆ Ici x from
        fun _ hu => h.trans hu.1.le),
      ← intervalIntegral.integral_of_le H.lt.le, intervalIntegral.integral_const,
      H.plateau hx h, mul_one]
  · have : Ioc H.s H.t ∩ Ici x = Icc x H.t :=
      Set.ext fun _ => ⟨fun hu => ⟨hu.2, hu.1.2⟩, fun hu => ⟨⟨h.trans_le hu.1, hu.2⟩, hu.1⟩⟩
    rw [this, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le xt,
      intervalIntegral.integral_const, H.falling h.le xt,
      mul_div_cancel₀ _ (sub_pos.mpr H.lt).ne']

lemma average_partialSum (H : Hat) :
    ∫ u in H.s..H.t, S.partialSum w u =
      (H.t-H.s) • ∑' i, H.f (S.L i) • w i := by
  let s := S.through (exp H.t)
  have hc : ∀ i ∉ s, H.f (S.L i) • w i = 0 :=
    fun i hi => by rw [H.right (lt_of_not_ge (hi <| S.mem_through_exp.mpr ·)).le, zero_smul]
  rw [tsum_eq_sum hc, Finset.smul_sum]
  calc
    _ = ∫ u in H.s..H.t, ∑ i ∈ s, (Ici (S.L i)).indicator (fun _ => w i) u := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le H.lt.le]; exact fun _ hu => S.eq w hu.2
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (fun i _ => ii (S.L i) (w i))]
      exact Finset.sum_congr rfl fun i hi =>
        weight_eq H (S.half_lt_L i).le (S.mem_through_exp.mp hi) _

end OAI.NumberTheory.Langlands.PNT.Size
