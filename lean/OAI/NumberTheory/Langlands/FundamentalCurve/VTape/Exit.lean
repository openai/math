module

import Mathlib.MeasureTheory.Integral.Bochner.Set
public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.QuotientCapacity
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.RankedLaw

/-! Projecting through a rational layer. Approximation by finitely many
exit prices uniform in the other tensor factor. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Arith MeasureTheory Finset
open scoped Ac

/-- Finite weighted list; positivity separate. -/
structure Batch (A : Type) : Type 1 where
  ι : Type
  [fintype : Fintype ι]
  w : ι → ℝ
  val : ι → A

attribute [instance] Batch.fintype

def Batch.mass {A : Type} (b : Batch A) := ∑ j, b.w j

private lemma rounding (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hi : Integrable (fun x => x) μ) {δ : ℝ} (hd : 0 < δ) :
    ∃ b : Batch ℝ, b.mass = μ.real Set.univ ∧ (∀ j, 0 ≤ b.w j) ∧
      ∑ j, b.w j * b.val j = ∫ x, x ∂μ ∧
      ∀ (f : ℝ → ℝ) (c : ℝ), Integrable f μ → 0 ≤ c →
        (∀ x y, f x - f y ≤ c * |x-y|) →
        ∫ x, f x ∂μ ≤ ∑ j, b.w j * f (b.val j) + δ * b.mass * c := by
  by_cases hμ : μ = 0
  · subst μ
    exact ⟨⟨Empty, 0, 0⟩, by simp [Batch.mass]⟩
  have hm : 0 < μ.real Set.univ := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨pos_iff_ne_zero.mpr (mt Measure.measure_univ_eq_zero.mp hμ), measure_lt_top ..⟩
  obtain ⟨g,hg⟩ : ∃ g : SimpleFunc ℝ ℝ, ∫ x, ‖g x - x‖ ∂μ ≤ δ * μ.real Set.univ / 2 := by
    obtain ⟨_,h⟩ := ((tendsto_integral_norm_approxOn_sub measurable_id hi).eventually
      (ge_mem_nhds (show 0 < δ * μ.real Set.univ / 2 by positivity))).exists
    exact ⟨_,h⟩
  have gi := g.integrable_of_isFiniteMeasure (μ := μ)
  let s := (∫ x, g x - x ∂μ) / μ.real Set.univ
  have hs : μ.real Set.univ * s = ∫ x, g x - x ∂μ := mul_div_cancel₀ _ hm.ne'
  classical
  let U (j : g.range) := g ⁻¹' {j.val}
  have hU (j : g.range) : MeasurableSet (U j) := g.measurable (measurableSet_singleton _)
  let b : Batch ℝ := ⟨_, fun j => μ.real (U j), fun j => j.val - s⟩
  have avg (f : ℝ → ℝ) :
      ∑ j, b.w j * f (b.val j) = ∫ x, f (g x - s) ∂μ := by
    let F (j : g.range) := (U j).indicator (fun _ => f (b.val j))
    have hf (x : ℝ) : f (g x - s) = ∑ j, F j x := by
      rw [sum_eq_single (⟨g x,g.mem_range_self x⟩ : g.range)]
      · unfold F; rw [Set.indicator_of_mem (by rfl)]
      · intro j _ hj
        apply Set.indicator_of_notMem
        exact fun e => hj (Subtype.ext (Eq.symm e))
      · simp
    simp_rw [hf]
    unfold F
    rw [integral_finsetSum _ (fun j _ => (integrable_const _).indicator (hU j))]
    exact sum_congr rfl fun j _ => by rw [integral_indicator (hU j), setIntegral_const]; rfl
  have hb : b.mass = μ.real Set.univ := by simpa [Batch.mass] using avg (fun _ => 1)
  refine ⟨b,hb,fun _ => measureReal_nonneg,?_, ?_⟩
  · refine (avg id).trans ?_
    simp only [id_eq, integral_sub gi (integrable_const _), integral_const, smul_eq_mul,
      hs, integral_sub gi hi, sub_sub_cancel]
  intro f c hf hc h
  have hg' : μ.real Set.univ * |s| ≤ δ * μ.real Set.univ / 2 := by
    rw [← abs_of_pos hm, ← abs_mul, abs_of_pos hm, hs]
    rw [← Real.norm_eq_abs]
    exact le_trans (norm_integral_le_integral_norm _) hg
  have fi : Integrable (fun x => f (g x - s)) μ :=
    (g.map (fun x => f (x-s))).integrable_of_isFiniteMeasure
  have ii : Integrable (fun x => ‖g x - x‖) μ := (gi.sub hi).norm
  rw [avg, hb, ← sub_le_iff_le_add', ← integral_sub hf fi, mul_comm _ c]
  calc
    _ ≤ ∫ x, c * (‖g x - x‖ + |s|) ∂μ := by
      apply integral_mono (hf.sub fi) ((ii.add (integrable_const _)).const_mul _) (fun x => ?_)
      refine (h _ _).trans (mul_le_mul_of_nonneg_left ?_ hc)
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_sub_comm (g x), sub_sub_eq_add_sub,
        add_sub_right_comm x]
      exact abs_add_le ..
    _ ≤ _ := by
      rw [integral_const_mul, integral_add ii (integrable_const _), integral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) hc

variable {R : Arith} [Ambient R]

/-- The price of restricting the right factor from J to K is bounded
by capacities in the left factor at shifted prices. c normalizes. -/
structure Exit (B : R.Bundle) (J K : B.Cut) (δ c : ℝ) (b : Batch ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ b.w j
  mass : b.mass = (rk J - rk K) / c
  mean : ∑ j, b.w j * b.val j = ((B.d J).toReal - (B.d K).toReal) / c
  estimate {A : R.Bundle} (v : ℝ) {X : (A.tensor B).Cut} {U : A.Cut}
      (hj : X ≤ (tLeft _).sub J) (hk : X ≤ U.boxPlus K) :
    ((A.tensor B).degree.capacity X v -
      (A.tensor B).degree.capacity (X ⊓ (tLeft _).sub K) v) / c ≤
      ∑ j, b.w j * A.degree.capacity U (v + b.val j) + δ * b.mass * rk U

lemma exists_exit [ChargeTensorAPI] {B : R.Bundle} {J K : B.Cut}
    (hj : B.Rational J) (hk : B.Rational K) (h : K ≤ J)
    {δ c : ℝ} (hd : 0 < δ) (hc : 0 < c) :
    ∃ b, Exit B J K δ c b := by
  let L : hk.quotBundle.Cut := K.proj.push J
  have l₁ : K.proj.pull L = J := by rw [Mor.pull_push, Sb.ker_proj, sup_eq_left.mpr h]
  have l₂ := hk.ses.d_pull L
  rw [l₁] at l₂
  have hr : hk.quotBundle.Rational L := Bundle.d_ne_bot.mp fun e =>
    Bundle.d_ne_bot.mpr hj (by rw [l₂,e,EReal.add_bot])
  let D := hr.subbundle
  have hi : Integrable (fun x => x) D.slope := D.degree.hn_l1
  obtain ⟨b,hb,hb₀,hm,hf⟩ := rounding D.slope hi hd
  let b' : Batch ℝ := ⟨b.ι, fun j => b.w j / c, b.val⟩
  have hb' : b'.mass = b.mass / c := (sum_div ..).symm
  have hs (f : ℝ → ℝ) :
      ∑ j, b'.w j * f (b'.val j) = (∑ j, b.w j * f (b.val j)) / c := by
    rw [sum_div]
    exact sum_congr rfl fun j _ => div_mul_eq_mul_div ..
  refine ⟨b',fun j => div_nonneg (hb₀ j) hc.le, ?_, ?_, ?_⟩
  · have hd' : D.slope.real Set.univ = D.rank :=
      D.degree.hn.law_real_univ.trans (Sb.rk_top _)
    rw [hb', hb, hd', show D.rank = rk L from rfl, Sb.rk_eq, Sb.rk_eq, Sb.rk_eq,
      ← Length.sb_push_add _ K.proj J, Sb.ker_proj, inf_eq_right.mpr h,
      add_sub_cancel_right]
  · refine (hs id).trans ?_
    have hd' : (∫ x, x ∂D.slope) = D.deg := D.degree.mean_hn.trans D.degree_total
    simp only [id_eq]
    rw [hm, hd', l₂, hk.d_eq_subbundle, hr.d_eq_subbundle, ← EReal.coe_add,
      EReal.toReal_coe, EReal.toReal_coe, add_sub_cancel_left]
  intro A v X U hJ hK
  have hl : (aid A.gen ⊗ₐ K.proj).push X ≤ U.tensor L := by
    rw [Sb.tensor_eq_inf]
    refine le_inf (Mor.push_le_iff.mpr ?_) (((aid _ ⊗ₐ K.proj).push_mono hJ).trans ?_)
    · exact hK.trans_eq (pull_proj_cyl U K).symm
    · rw [← Sb.top_tensor, Sb.push_tensor, Mor.aid_push, Sb.top_tensor]
  have hv := capacity_exact (hk.ses.left A) v X
  rw [ker_proj_right, ← sub_le_iff_le_add'] at hv
  refine le_trans (div_le_div_of_nonneg_right (hv.trans
    ((A.tensor hk.quotBundle).degree.capacity_mono hl _)) hc.le) ?_
  rw [hr.capacity_tensor', hs (fun x => A.degree.capacity U (v + x)), hb', ← mul_div_assoc, div_mul_eq_mul_div,
    ← add_div]
  refine div_le_div_of_nonneg_right (hf _ _ (A.degree.integrable_capacity U v hi) (rk_nonneg _) ?_) hc.le
  intro x y
  rcases le_total x y with h|h
  · exact (sub_nonpos.mpr (A.degree.capacity_monotone U (by linarith))).trans
      (mul_nonneg (rk_nonneg _) (abs_nonneg _))
  · rw [mul_comm, abs_of_nonneg (by linarith)]
    exact (A.degree.capacity_sub_le U (show v+y ≤ v+x by linarith)).trans_eq (by ring)

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape
