module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealLaw

/-! Distance and completeness on cone representatives. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand
open ArithmeticIntersections Arith MeasureTheory Filter Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g h : X → ℝ}

def rollGap (μ : Measure X) (f g : X → ℝ) :=
  ∫ x, |f x - g x| ∂μ

lemma rollGap_nonneg (μ : Measure X) (f g : X → ℝ) : 0 ≤ rollGap μ f g :=
  integral_nonneg fun _ => abs_nonneg _

lemma rollGap_comm (μ : Measure X) (f g : X → ℝ) : rollGap μ f g = rollGap μ g f :=
  integral_congr_ae (.of_forall fun _ => abs_sub_comm ..)

lemma rollGap_zero (a : InCone μ f) (b : InCone μ g) :
    rollGap μ f g = 0 ↔ f =ᵐ[μ] g := by
  rw [rollGap, integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _)
    (a.integrable.sub' b.integrable).abs]
  exact eventually_congr (.of_forall fun _ => abs_eq_zero.trans sub_eq_zero)

lemma rollGap_triangle (a : InCone μ f) (b : InCone μ g) (c : InCone μ h) :
    rollGap μ f h ≤ rollGap μ f g + rollGap μ g h := by
  have i := (a.integrable.sub' b.integrable).abs
  have j := (b.integrable.sub' c.integrable).abs
  rw [rollGap,rollGap,rollGap,← integral_add i j]
  exact integral_mono (a.integrable.sub' c.integrable).abs (i.add j) (fun _ => abs_sub_le ..)


lemma rollGap_complete {f : ℕ → X → ℝ} (a : ∀ n, InCone μ (f n))
    (h : Tendsto (fun i : ℕ × ℕ => rollGap μ (f i.1) (f i.2)) atTop (𝓝 0)) :
    ∃ g, InCone μ g ∧ Tendsto (fun i => rollGap μ (f i) g) atTop (𝓝 0) := by
  let u i := (a i).integrable.toL1 (f i)
  have e i : u i =ᵐ[μ] f i := (a i).integrable.coeFn_toL1
  have hu : CauchySeq u := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    refine h.congr (fun (i,j) => ?_)
    rw [L1.dist_eq_integral_dist]
    refine integral_congr_ae ?_
    filter_upwards [e i, e j] with x hi hj
    rw [hi,hj,Real.dist_eq]
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete hu
  refine ⟨fun x => |g x|, ⟨fun _ => abs_nonneg _,(L1.integrable_coeFn g).abs⟩,
    squeeze_zero (fun _ => rollGap_nonneg ..) (fun i => ?_) (tendsto_iff_dist_tendsto_zero.mp hg)⟩
  rw [L1.dist_eq_integral_dist]
  simp only [Real.dist_eq]
  refine integral_mono_ae ((a i).integrable.sub (L1.integrable_coeFn g).abs).abs
    ((L1.integrable_coeFn _).sub (L1.integrable_coeFn _)).abs ?_
  filter_upwards [e i] with x hx
  simpa only [Pi.sub_apply,hx,abs_of_nonneg ((a i).nonneg x)]
    using abs_abs_sub_abs_le_abs_sub (f i x) (g x)

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
