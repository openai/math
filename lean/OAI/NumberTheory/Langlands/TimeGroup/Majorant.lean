module

public import OAI.NumberTheory.Langlands.TimeGroup.LogTail
public import OAI.NumberTheory.Langlands.TimeGroup.Cylinder
public import OAI.NumberTheory.Langlands.FiniteOffOne
import OAI.NumberTheory.Langlands.TimeGroup.LogTail.LogTailIntegral
import OAI.NumberTheory.Langlands.LieCompact
import OAI.LieTheory.Langlands.Prod
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Integrable majorants for the conjugates of a test vanishing at one

Uses logarithmic tails after descent to a Lie level.
-/

public section

namespace OAI.NumberTheory.Langlands.TimeGroup

open LieTheory.Langlands

open _root_.MeasureTheory Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]

lemma expBox_conj {r : ℝ} {z : TimeGroup G} (hz : z ∈ expBox r) (a : TimeGroup G) :
    a * z * a⁻¹ ∈ expBox r := by
  obtain ⟨ht,X,hX,hz⟩ := hz
  refine ⟨?_, LieAlg.Ad a.2 X, by rwa [LieAlg.norm_Ad], ?_⟩
  · rwa [Prod.fst_mul, Prod.fst_mul, Prod.fst_inv, mul_comm a.1, mul_inv_cancel_right]
  · rw [LieAlg.exp_Ad, hz]
    rfl

lemma bound_expBox {f : TimeGroup G → E} (h : Smooth f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc (0 : ℝ) 1, ∀ z ∈ expBox r, ‖f z - f 1‖ ≤ C * r := by
  let p (x : ℝ × LieAlg G) : TimeGroup G := (.ofAdd x.1, LieAlg.exp x.2)
  have hp (x) : PlotAt ∞ p x :=
    ((plotAt_ofAdd _).comp contDiffAt_fst).prodMk (plotAt_exp.comp contDiffAt_snd)
  have hf : ContDiff ℝ ∞ (f ∘ p) :=
    contDiff_iff_contDiffAt.mpr fun _ => h.comp_plotAt (hp _)
  obtain ⟨C,hC⟩ := hf.contDiffOn.exists_lipschitzOnWith (by simp) (convex_closedBall 0 1)
    (isCompact_closedBall _ _)
  refine ⟨C,C.coe_nonneg,?_⟩
  rintro r hr z ⟨ht,X,hX,hz⟩
  let x := (z.1.toAdd, X)
  have hx : dist x 0 ≤ r := by
    rw [dist_zero_right, Prod.norm_def]
    exact max_le ht hX
  have h0 := hC.dist_le_mul x (Metric.mem_closedBall.mpr (hx.trans hr.2)) (0 : ℝ × LieAlg G)
    (Metric.mem_closedBall_self (by norm_num))
  rw [Function.comp_apply, Function.comp_apply, show p x = z by simp [p,x,hz],
    show p 0 = 1 from Prod.ext rfl LieAlg.exp_zero, dist_eq_norm] at h0
  exact h0.trans (mul_le_mul_of_nonneg_left hx C.coe_nonneg)

variable [MeasurableSpace G] [BorelSpace G]

private lemma majorant_lie {f : TimeGroup G → E} (h : Smooth f) (h0 : f 1 = 0)
    {T M : ℝ} (hs : ∀ z, T < |z.1.toAdd| → f z = 0) (hb : ∀ z, ‖f z‖ ≤ M)
    {ν : Measure (TimeGroup G)} (ht : LogTail ν) :
    ∃ g : TimeGroup G → ℝ, Measurable g ∧ Integrable g ν ∧ g 1 = 0 ∧
      ∀ a z, ‖f (a * z * a⁻¹)‖ ≤ g z := by
  let g z := ⨆ a, ‖f (a * z * a⁻¹)‖
  have hd (z) : BddAbove (range (fun a => ‖f (a * z * a⁻¹)‖)) :=
    ⟨M, by rintro _ ⟨a,rfl⟩; exact hb _⟩
  have hm : Measurable g := (lowerSemicontinuous_ciSup hd fun a =>
    (h.continuous.comp (show Continuous (fun z => a * z * a⁻¹) by
      fun_prop)).norm.lowerSemicontinuous).measurable
  have hle a z : ‖f (a * z * a⁻¹)‖ ≤ g z := le_ciSup (hd z) a
  have hn z : ‖g z‖ = g z := Real.norm_of_nonneg ((norm_nonneg _).trans (hle 1 z))
  refine ⟨g,hm,?_,by simp [g,h0],hle⟩
  obtain ⟨L,_,hL⟩ := bound_expBox h
  apply ht.integrable (M := M) (T := T) (L := L) hm.aestronglyMeasurable
  · intro z; rw [hn]; exact ciSup_le fun _ => hb _
  · intro z hz
    have e a : f (a * z * a⁻¹) = 0 := hs _ (by
      rwa [Prod.fst_mul, Prod.fst_mul, Prod.fst_inv, mul_comm a.1, mul_inv_cancel_right])
    simp [g,e]
  · intro r hr z hz
    rw [hn]
    exact ciSup_le fun a => by simpa [h0] using hL r hr _ (expBox_conj hz a)

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]

lemma CylTest.exists_conj_majorant {f : TimeGroup K → E} (h : CylTest f) (h0 : f 1 = 0)
    {ν : Measure (TimeGroup K)}
    (ht : ∀ q : LieQuotient K, LogTail (mapOffOne (map q.proj) ν)) :
    ∃ g : TimeGroup K → ℝ, Measurable g ∧ Integrable g ν ∧ ∀ a z, ‖f (a * z * a⁻¹)‖ ≤ g z := by
  obtain ⟨q,f,hf,rfl⟩ := h.cylSmooth
  have hp : Continuous (map q.proj) := (map q.proj).continuous
  obtain ⟨M,hM⟩ := h.hasCompactSupport.exists_bound_of_continuous (hf.continuous.comp hp)
  have surj : Function.Surjective (map q.proj) := by
    rintro ⟨t,k⟩
    obtain ⟨x,rfl⟩ := q.proj_surjective k
    exact ⟨(t,x),rfl⟩
  obtain ⟨T,hT⟩ := h.hasCompactSupport.bddAbove_image
    (show ContinuousOn (fun z => |z.1.toAdd|) _ from Continuous.continuousOn (by fun_prop))
  have hs : ∀ z, T < |z.1.toAdd| → f z = 0 := by
    rintro z hz
    obtain ⟨x,rfl⟩ := surj z
    by_contra hn
    exact hz.not_ge (hT ⟨x, subset_tsupport _ hn, rfl⟩)
  obtain ⟨g,hm,hi,hg,hle⟩ := majorant_lie hf (by simpa using h0) hs
    (M := M) (surj.forall.mpr hM) (ht q)
  refine ⟨_,hm.comp hp.measurable,?_,?_⟩
  · apply (integrable_map_measure hm.aestronglyMeasurable hp.measurable.aemeasurable).mp
    rw [mapOffOne_eq_restrict_map hp.measurable.aemeasurable] at hi
    refine (integrableOn_iff_integrable_of_support_subset (s := {1}ᶜ) ?_).mp hi
    rintro z hz (rfl : z = 1)
    exact hz hg
  · simp only [Function.comp_apply, map_mul, map_inv]
    exact fun _ _ => hle _ _

end OAI.NumberTheory.Langlands.TimeGroup
