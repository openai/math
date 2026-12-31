module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.Receipt
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Model
public import OAI.NumberTheory.Langlands.UFrame.Observe
public import OAI.NumberTheory.Langlands.Mean.Measure
import OAI.NumberTheory.Langlands.Tensor.Price.Measurable

/-! # Averaging thermal scenarios -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal

open Bose Tensor Filter Topology Matrix Kronecker Classical
open scoped Ac

variable {K : Type} [Field K] {T : Thermal K} {A B D E : Row Wires}

open MeasureTheory

lemma measurable_price (T : Thermal K) (x y : T.Raw A) (J : ℝ) (i : Index) :
    Measurable (T.price x y J i) := by
  let f t w := (T.p i w).cost (connect (i.s*J) (x.dn i t) (y.up i t))
  have h : Measurable (fun w => f (T.tag i w) w) := by
    intro s hs
    rw [show (fun w => f (T.tag i w) w) ⁻¹' s =
        ⋃ t, {w | T.tag i w = t} ∩ (f t ⁻¹' s) by ext; simp]
    refine MeasurableSet.iUnion fun t => (T.measurable_tag i t).inter ?_
    exact ((Price.measurable_cost _).comp (T.measurable_p i)) hs
  exact (trim_mono i _).measurable.comp h

def mean (T : Thermal K) (i : Index) := (Mean.exists_integral (T.μ i)).choose

def samples (T : Thermal K) : Measure T.Scenario := omega.loeb T.mean

instance (T : Thermal K) : IsProbabilityMeasure T.samples :=
  inferInstanceAs (IsProbabilityMeasure (omega.loeb T.mean))

lemma obs_integral {f : ∀ i, T.Sample i → ℝ} {F : T.Scenario → ℝ}
    (h : omega.ObsLim f F) (mf : ∀ i, Measurable (f i)) :
    Tendsto (fun i => ∫ w, f i w ∂(T.μ i)) omega.f (𝓝 (∫ a, F a ∂T.samples)) := by
  obtain ⟨c,hc,_⟩ := h.bounded
  apply (h.integral T.mean).congr'
  filter_upwards [hc] with i hi
  exact (Mean.exists_integral (T.μ i)).choose_spec _
    (Integrable.of_bound (mf i).aestronglyMeasurable c (Eventually.of_forall hi))

variable [SheetAPI] [ForkAPI] [ClearAPI] [RecoveryAPI.{0}]

/-- Scenario output. -/
def spot (x y : T.charts A) (J : ℝ) (a : T.Scenario) := a.bill.Q x y J

section
variable (x y : T.charts A) {J : ℝ} (hJ : 0 < J)
include hJ

lemma spot_obs :
    omega.ObsLim (fun i w => Real.exp ((T.price x.1 y.1 J i w).toReal / J)) (spot x y J) := by
  intro s
  apply (Scenario.tends_Q (omega.cls s) x y hJ).congr'
  filter_upwards [UFrame.Germ.rep_cls (U := omega) s] with i hi
  rw [hi]

lemma int_spot : Integrable (spot x y J) T.samples :=
  (spot_obs x y hJ).integrable T.mean

lemma tends_spot :
    Tendsto (fun i => ∫ w, Real.exp ((T.price x.1 y.1 J i w).toReal / J) ∂(T.μ i))
      omega.f (𝓝 (∫ a, spot x y J a ∂T.samples)) := by
  refine obs_integral (spot_obs x y hJ) (fun i => ?_)
  exact ((T.measurable_price x.1 y.1 J i).ereal_toReal.div_const J).exp

lemma integral_spot : ∫ a, spot x y J a ∂T.samples = T.Q x.1 y.1 J :=
  (tends_spot x y hJ).limUnder_eq.symm

end

theorem raw_law (T : Thermal K) : RawLaw T where
  measurable_price := T.measurable_price
  price_mul := Ops.price_mul T
  price_act := Ops.price_act T
  good_zero := Ops.good_zero
  good_shift := Ops.good_shift
  good_act := Ops.good_act
  good_sum := Ops.good_sum ClearAPI.clear
  good_mul := Ops.good_mul
  price_bounded hx hy _ hJ := uniform_price (T := T) ⟨_,hx⟩ ⟨_,hy⟩ hJ
  tendsto_Q hx hy _ hJ := by
    have h := tends_spot (T := T) ⟨_,hx⟩ ⟨_,hy⟩ hJ
    erw [integral_spot _ _ hJ] at h
    exact h

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal
