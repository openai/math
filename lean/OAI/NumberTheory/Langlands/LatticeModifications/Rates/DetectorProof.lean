module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Detector
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.SparseGrade
import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.Combinatorics.Langlands.GapSup
import OAI.CategoryTheory.Langlands.GenRedGap

/-!
# From detector hypotheses to coverage and mask size
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands Combinatorics.Langlands
open Real ProbabilityTheory _root_.MeasureTheory
open scoped Ac NNReal

section

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {f g : Score L} {V : ℝ}

public lemma Similar.symm (h : Similar V f g) : Similar V g f := by
  obtain ⟨v,hv,k⟩ := h
  refine ⟨v,hv,?_⟩
  rw [← Score.map_neg_diffLaw, k, gaussianReal_map_neg, neg_zero]

lemma Similar.gap_le (h : Similar V f g) (s t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    gap (f.ge s) (g.ge t) ≤ exp (-u*(s-t)+V*u^2/2) := by
  have l : gap (f.ge s) (g.ge t) ≤ (f.diffLaw g).real (Set.Ici (s-t)) := by
    rw [← Score.pairLaw_gap, Score.diffLaw, measureReal_def, measureReal_def,
        Measure.map_apply (by fun_prop) measurableSet_Ici]
    exact measureReal_mono fun x hx => show s-t ≤ x.1 - x.2 from sub_le_sub hx.1 (le_of_lt hx.2)
  refine l.trans ?_
  obtain ⟨v,hv,k⟩ := h
  rw [k]
  refine (measure_ge_le_exp_mul_mgf (X := id) _ hu (integrable_exp_mul_gaussianReal _)).trans ?_
  rw [mgf_id_gaussianReal, ← exp_add, zero_mul, zero_add]
  gcongr; exact hv

lemma Similar.cost {B E r : ℝ} (h : Similar (1/B^50/r) f g) (hB : 2 ≤ B)
    (he : E ≤ B^4) (hr : 0 < r) {s t : ℝ} (hst : s-t = 1/B^10) :
    gap (f.ge s) (g.ge t) ≤ exp (-r*(E/2+1/B^10)) := by
  have bp : 0 < B := by linarith
  have b1 : 1 ≤ B := by linarith
  refine (h.gap_le s t (u := r*B^40) (by positivity)).trans ?_
  rw [exp_le_exp, hst, show -(r*B^40) * (1/B^10) + 1/B^50/r*(r*B^40)^2/2 =
    -r*(B^30/2) by field_simp; ring]
  apply mul_le_mul_of_nonpos_left _ (by linarith)
  · have := pow_le_pow_right₀ b1 (show 6 ≤ 30 by decide)
    have k := one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (n := 10) b1)
    have H := pow_le_pow_left₀ (by norm_num) hB 2
    nlinarith [one_le_pow₀ (n := 4) b1]

end

lemma KernelCost {L : Type*} [Lattice L] [Ranked L] [OrderBot L]
    {ι : Type*} [Fintype ι] (d y : ι → L) (k : L) (ε : ℝ)
    (h : ∀ i, gap (d i) (y i) ≤ ε) (hk : ∀ i, d i ≤ k)
    (hr : rk k ≤ ∑ i, rk (d i)) :
    gap k (Finset.univ.sup y) ≤ Fintype.card ι * ε +
      (∑ i, rk (y i) - rk (Finset.univ.sup y)) := by
  have G : ∀ a b : L, gap a b = gap b a + rk a - rk b := by
    intros; simp only [gap_eq]; rw [sup_comm]; ring
  have q : gap (Finset.univ.sup y) k ≤
      ∑ i, (ε + rk (y i) - rk (d i)) := by
    refine ((gap_anti_right (Finset.sup_le (fun i _ => hk i)) _).trans
      (gap_sup Finset.univ y d)).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [G]
    gcongr; apply h
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at q
  rw [G]
  linarith

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C]
  [Measured C] [LengthComplete C]
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
  {D : Vox A p C}
variable {L : Lab K}

lemma sensor_gap {m : Micro} {E B H s t : ℝ} (hB : 2 ≤ B)
    (he : E ≤ B^4) (hH : 0 ≤ H) {f g : Score (D.cuts L)}
    (h : Similar (1/B^50/workerClock m) f g)
    (hst : s-t = 1/B^10) :
    gap (genRed H (f.ge s)) (genRed H (g.ge t)) ≤
      H * exp (-workerClock m * (E/2+1/B^10)) := by
  refine ((genRedMono H _).gap_le ..).trans ?_
  rw [genRedMono_scale, max_eq_left hH]
  exact mul_le_mul_of_nonneg_left (h.cost hB he (workerClock_pos m) hst) hH

public theorem detects (grade : SparseGrade D)
    {m : Micro} {E B : ℝ} (hB : 2 ≤ B) (he : E ≤ B^4)
    (hn : 2 * (pot m.M 0.0001)^2 ≤
      exp (workerClock m * (1/B^10-1/B^20))) :
    Detects D m B L E := by
  have bp : 0 < B := by linarith
  let W := pot m.M 0.0001
  let P := exp (-workerClock m * (E/2+1/B^10))
  have hw : 1 ≤ W := one_le_exp (by positivity)
  have hp : 0 < P := exp_pos _
  have bound : 2 * W^2 * P ≤ netFog m B E := by
    refine (mul_le_mul_of_nonneg_right hn hp.le).trans ?_
    unfold P netFog
    rw [← exp_add]
    exact le_of_eq (by ring_nf)
  constructor
  · rintro k y x u H l w hH hx ⟨f,hf,hle⟩ hfee
    refine Or.inr ⟨y, _, hx, hfee, ?_⟩
    refine ((gap_anti_right (genRed_mono H hle) _).trans
      (sensor_gap hB he hH hf.symm ?_)).trans ?_
    · ring
    · exact mul_le_mul_of_nonneg_left
        ((le_mul_of_one_le_left hp.le (by nlinarith : 1 ≤ 2 * W^2)).trans bound) hH
  · rintro k n H hH hfit hsp ⟨f,hf,hle,hr⟩
    let d i := sensorCut B E (n.loss i) (f i)
    refine (KernelCost (fun i => genRed H (d i)) _ _ (H*P)
      (fun i => sensor_gap hB he hH (hf i) (by ring))
      (fun i => genRed_mono H (hle i))
      (by
        simp only [rk_genRed, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hr (by positivity))).trans ?_
    refine (add_le_add le_rfl (grade m n hH (by positivity) hfit.energy hsp)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left bound hH)
    rw [show H * (2 * W^2 * P) = W^2 * (H*P) + H * (W^2 * P) by ring]
    have hc : Fintype.card n.Idx ≤ W := hfit.count
    gcongr
    nlinarith

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
