module

public import OAI.NumberTheory.Langlands.Recording.Record.RecordWidth
public import OAI.NumberTheory.Langlands.Recording.CrossMoment
import OAI.NumberTheory.Langlands.Recording.Grading.GradingLaw
import OAI.NumberTheory.Langlands.Score.NormalizedBounds

/-!
# Consequences of drift

* record means close to conditional expectations (of the input sector means)
* width comparison in average with tests allowed to vary by record
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Recording.Record

open scoped BigOperators

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

lemma expect_bound {f : Ω → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : 𝔼 w, f w ^ 2 ≤ b^2) :
    𝔼 w, f w ≤ b := by
  have g := CrossMoment.expect (fun w => CrossMoment.prod 1 (f w))
  simp only [one_mul,one_pow,Finset.expect_const Finset.univ_nonempty] at g
  exact (le_abs_self _).trans (g.abs_le_of_one hb le_rfl h)

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
  {S : Type} [Fintype S] {X : S → C}

omit [Nonempty Ω] in
lemma charge_bound (x : Ω → S → ℝ) {b : ℝ} (hx : ∀ s, 𝔼 w, x w s ^ 2 ≤ b ^ 2) :
    (𝔼 w, Score.chargeRms X (x w)^2) ≤ b^2 := by
  simp only [chargeRms_sq, Finset.expect_sum_comm, ← Finset.mul_expect]
  calc
    _ ≤ ∑ s, bipro.share X s * b ^ 2 :=
      Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (hx s) (bipro.share_nonneg ..)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) (bipro.sum_share_le_one X)

variable [Tensor C] [TensorMeasured C] {I L R : Type} [Fintype I]
  [Fintype L] [LinearOrder L] [Fintype R] [LinearOrder R]
  {p : S → Equiv.Perm I} {A : Room I C} {P : A.PairLayers L}
  {r : Label S I L R} {F : Score (Sb (bipro X))} {ε t : ℝ} {hr : Ordered r}

public lemma Drift.mean (h : Drift p P hr F ε)
    (hp : ∀ i j, (P i j).Valid) (hf : F.L2)
    [∀ z, Fintype (Fiber r z)] (o : LinearOrder S) :
    ∑ z, weight X p P r z * ((grade p P r F z).nmean -
      ∑ a, bipro.share (out X p P r z) a * F.headMean o a.1.1)^2 ≤ ε^2 := by
  refine le_trans ?_ (h o)
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg ..)
  rw [← Score.sum_headMean ((grading X p hr hp).l2 hf z).l1 (hr.order o z),
    ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  exact CrossMoment.sq_weighted_le (bipro.share_nonneg _)
    (bipro.sum_share_le_one _) (error p P hr F o z)

public lemma Drift.average [DecidableEq I]
    (h : Drift p P hr F ε) (he : 0 ≤ ε) (hf : F.InRange (-1) 1)
    (hp : ∀ i j, (P i j).Valid)
    (ha : A.Pos) (hx : 0 < len C (bipro X))
    (x : Ω → S → ℝ) (g : Ω → R → S → ℝ) (hg : ∀ z s, 𝔼 w, g w z s ^ 2 ≤ 1)
    (ht : 0 ≤ t) (hc : ∀ s, 𝔼 w, (x w s - cond p P r (g w) s)^2 ≤ t^2) :
    𝔼 w, F.width (x w) ≤
      ∑ z, weight X p P r z * (𝔼 w, (grade p P r F z).width (test (g w) z))
      + 2 * ε + 2 * t := by
  classical
  have htest : 𝔼 w, testRms X p P r (g w) ≤ 1 := by
    apply expect_bound zero_le_one
    simp only [testRms_sq, ← chargeRms_sq, Finset.expect_sum_comm, ← Finset.mul_expect]
    calc
      _ ≤ ∑ z, weight X p P r z * 1 ^ 2 :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
          (charge_bound _ (fun a => by rw [one_pow]; exact hg z _))
          (weight_nonneg ..)
      _ = _ := by rw [← Finset.sum_mul, sum_weight X p P r hp ha hx, one_mul]
  have hw (w : Ω) :
      F.width (x w) ≤
      ∑ z, weight X p P r z * (grade p P r F z).width (test (g w) z)
      + 2 * testRms X p P r (g w) * ε
      + 2 * Score.chargeRms X (x w - cond p P r (g w)) := by
    refine le_trans ?_ (add_le_add (h.cond_width (g w) he hf.l2 hp) le_rfl)
    rw [← sub_le_iff_le_add']
    refine (le_abs_self _).trans ((Score.width_abs_sub_le hf.l2 ..).trans
      ((Score.width_le hf.l2 _).trans ?_))
    exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (Score.chargeRms_nonneg ..))
      (hf.nd2_zero_le zero_le_one)
  replace hw := Finset.expect_le_expect (s := Finset.univ) (fun w _ => hw w)
  simp only [Finset.expect_add_distrib, Finset.expect_sum_comm, ← Finset.mul_expect,
    ← Finset.expect_mul] at hw
  refine hw.trans (add_le_add (add_le_add le_rfl ?_)
    (mul_le_mul_of_nonneg_left (expect_bound ht (charge_bound _ hc)) (by norm_num)))
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) htest) he

end OAI.NumberTheory.Langlands.Recording.Record
