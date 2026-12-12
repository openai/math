module

public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.LocalData
public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.WeightFormula
import OAI.NumberTheory.Transcendence.Arith.Place.Budget
import OAI.NumberTheory.Transcendence.Schanuel.Places.Invariance
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
## A law paying the product formula

Require simultaneous payment on all tensors (and stationarity
under translation). Use an invariant mean and Riesz representation
to meet all the constraints. Inconsistency implies inconsistency
even *on one tensor*, since we can combine by tensor product.
But the height obstruction and the local two-term splittings already
guarantee consistency on any one tensor.

Payment on a tensor is an inequality on a weighted sum over all places.
We pay even with any truncation of the sum to sufficiently many
places.

### Credits

The same surplus-combination argument as in PeriodRelations
(Surplus, Ledger, Balance) and IteratedPeriods
(draw solvent).
Adapting for this different product-formula setting.

Directly using the stationary extension theorem from Schanuel.Places.Invariance.
That lemma even works for a class of unbounded integrands not needed
here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice ExactCosts HeightBound Arith
open scoped Classical Matrix Kronecker

variable {K : Type} [Field K]
variable {I X Y Z : Type}

open MeasureTheory Filter Topology

variable [NumberField K]

/-- A pick of quotes across all places. -/
def Whole (B : ConicProfile K) := (v : Place K) → localPriceSpace B v

namespace Whole

variable {B : ConicProfile K}

instance : TopologicalSpace (Whole B) := inferInstanceAs (TopologicalSpace ((v : _) → localPriceSpace B v))
instance : MeasurableSpace (Whole B) := borel _
instance : BorelSpace (Whole B) := ⟨rfl⟩

instance : T2Space (Whole B) := inferInstanceAs (T2Space ((v : _) → localPriceSpace B v))

instance : CompactSpace (Whole B) := by
  have (v : Place K) : CompactSpace (localPriceSpace B v) :=
    isCompact_iff_compactSpace.mp (compact_stockpile B v)
  exact inferInstanceAs (CompactSpace ((v : _) → localPriceSpace B v))

def slip (w : Whole B) (v : Place K) := (w v).val

lemma quote (w : Whole B) (v : Place K) : Quote B v 1 (w.slip v) :=
  (pile B v).valid (w v).property

lemma continuous_slip (v : Place K) : Continuous (fun w : Whole B => w.slip v) :=
  continuous_subtype_val.comp (continuous_apply v)

def spin (z : Plane) (w : Whole B) : Whole B :=
  fun v => ⟨_, (pile B v).stable (w v).property z⟩

lemma spin_slip (z : Plane) (w : Whole B) (v : Place K) :
    (w.spin z).slip v = (w.slip v).shift z := rfl

lemma continuous_spin (z : Plane) : Continuous (spin (B := B) z) :=
  continuous_pi fun _ => Continuous.subtype_mk
    ((Slip.continuous_shift z).comp (continuous_slip _)) _

lemma spin_add (y z : Plane) (w : Whole B) :
    (w.spin y).spin z = w.spin (z + y) := by
  rw [add_comm]
  exact funext fun _ => Subtype.ext (Slip.shift_shift ..)

section
variable [Finite X] [Nonempty X] (w : Whole B) (v : Place K) (L : Layout Plane X)

def ask (x : X → K) := Real.log ((w.slip v).ρ L x)

def gain (x : X → K) := w.ask v L x - B.log L x

lemma positive {x} (hx : x ≠ 0) : 0 < (w.slip v).ρ L x :=
  (w.quote v).strict zero_lt_one L hx

lemma continuous_ask (x : X → K) : Continuous (fun w : Whole B => w.ask v L x) := by
  by_cases hx : x = 0
  · simp [hx, ask, (quote _ _).zero, continuous_const]
  · exact ((Slip.continuous_ρ ..).comp (continuous_slip _)).log
      (fun w => (w.positive v L hx).ne')

lemma continuous_gain (x : X → K) : Continuous (fun w : Whole B => w.gain v L x) :=
  (continuous_ask ..).sub continuous_const

lemma gain_spin (x : X → K) (z) :
    (w.spin z).gain v L x = w.gain v (L.map (z + ·)) x := by
  simp [gain,ask,spin_slip,Slip.shift_ρ,ConicProfile.log,ice,stable B]

lemma gain_mul [Finite Y] [Nonempty Y] (N : Layout Plane Y)
    {x y} (hx : x ≠ 0) (hy : y ≠ 0) :
    w.gain v (L.prod N) (tmul x y) = w.gain v L x + w.gain v N y := by
  unfold gain ask
  rw [(w.quote v).mul zero_lt_one (Set.subset_univ _) (Set.subset_univ _),
    Real.log_mul (w.positive v _ hx).ne' (w.positive v _ hy).ne']
  have e : B.log (L.prod N) (tmul x y) = B.log L x + B.log N y := by
    change Real.log (B.ρ ..) = _
    rw [cold_mul]
    exact Real.log_mul (B.pos L hx).ne' (B.pos N hy).ne'
  rw [e,add_sub_add_comm]

end

lemma gain_le [Fintype X] [Nonempty X] (w : Whole B) (v : Place K)
    (L : Layout Plane X) {x} (hx : x ≠ 0) : w.gain v L x ≤ Real.log (F v x) := by
  have up := (w.quote v).upper L x
  rw [cap,Real.rpow_one] at up
  unfold gain
  exact sub_le_iff_le_add'.mpr ((Real.log_le_log (w.positive v _ hx) up).trans_eq
    (Real.log_mul (B.pos L hx).ne' (F_pos v hx).ne'))

end Whole

variable {B : ConicProfile K}
open TensorPrice

def bonus [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → K)
    (s : Finset (Place K)) (w : Whole B) : ℝ :=
  ∑ v ∈ s, v.weight * w.gain v L x

/- Want these to have nonnegative expectation (if continuous).
The constraint set defined this way is automatically additive:
a sum of bonuses is a bonus. Also contains all the actual tests we need:
bonuses truncated to sufficiently many places, since taking yet more
places can only decrease the bonus. -/
private def payout (f : Whole B → ℝ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (L : Layout Plane X) (x : X → K),
    x ≠ 0 ∧ ∀ᶠ s in atTop, ∀ w, bonus L x s w ≤ f w

private lemma add_pay {f g : Whole B → ℝ} (hf : payout f) (hg : payout g) :
    payout (f + g) := by
  obtain ⟨X,_,_,L,x,hx,hf⟩ := hf
  obtain ⟨Y,_,_,N,y,hy,hg⟩ := hg
  refine ⟨X × Y,inferInstance,inferInstance,L.prod N,tmul x y,?_,?_⟩
  · -- As PeriodRelations Ledger
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
    exact fun h => mul_ne_zero hi hj (congrFun h (i,j))
  filter_upwards [hf,hg] with s h h' w
  simp only [bonus,w.gain_mul _ L N hx hy,mul_add,Finset.sum_add_distrib]
  exact add_le_add (h w) (h' w)

private lemma spin_pay {f : Whole B → ℝ} (hf : payout f) (z : Plane) :
    payout (f ∘ Whole.spin z) := by
  obtain ⟨X,_,_,L,x,hx,hf⟩ := hf
  refine ⟨X,inferInstance,inferInstance,L.map (z + ·),x,hx,?_⟩
  filter_upwards [hf] with s h w
  simpa only [bonus,Whole.gain_spin,Function.comp_apply] using h (w.spin z)

private lemma pay_pos {f : Whole B → ℝ} (h : 0 ≤ f) : payout f := by
  let L := Layout.subsingle Plane Unit
  refine ⟨Unit,inferInstance,inferInstance,L,1,one_ne_zero,
    Eventually.of_forall fun s w => le_trans ?_ (h w)⟩
  refine Finset.sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos
    (Place.weight_pos _).le ((w.gain_le v L one_ne_zero).trans ?_)
  simp [F]

variable {p : Price K Plane}

section
variable [Fintype X] [Nonempty X] (L : Layout Plane X)

omit [Nonempty X] in
private lemma cover {x : X → K} (hx : x ≠ 0) :
    ∀ᶠ s : Finset (Place K) in atTop, ∀ v ∉ s, ¬v.IsInf ∧ F v x = 1 := by
  let bad := eventually_cofinite.mp (Place.eventually_not_isInf.and (eventually_F hx))
  exact (eventually_ge_atTop bad.toFinset).mono
    (fun _ hs _ hv => of_not_not fun hb => hv (hs (bad.mem_toFinset.mpr hb)))

private lemma bonus_pay {x} (hx : x ≠ 0) :
    ∀ᶠ s in atTop, payout (B := B) (bonus L x s) := by
  filter_upwards [cover hx] with s h
  refine ⟨X,inferInstance,inferInstance,L,x,hx,?_⟩
  filter_upwards [eventually_ge_atTop s] with u hu w
  refine Finset.sum_le_sum_of_subset_of_nonpos hu fun v _ hv =>
    mul_nonpos_of_nonneg_of_nonpos (Place.weight_pos _).le ?_
  exact (w.gain_le v L hx).trans_eq (by rw [(h v hv).2,Real.log_one])

-- For a single test, as IteratedPeriods Draw. Here at all places.
private lemma pay_one (hp : HeightBound.Height p) (hm : Matches p B)
    {x} (hx : x ≠ 0) :
    ∃ w : Whole B, ∀ᶠ s in atTop, 0 ≤ bonus L x s w := by
  choose q hq hc using fun v => (pile B v).trades L hx
  let w : Whole B := fun v => ⟨q v,hq v⟩
  refine ⟨w,?_⟩
  filter_upwards [cover hx] with s hs
  have outer v (hv : v ∉ s) i : v.abv (x i) ≤ 1 := by
    have hF := (hs v hv).2
    rw [F,ite_eq_right (show v.base ≠ none from (hs v hv).1)] at hF
    exact (Place.le_abvMax v (Set.finite_range x) i).trans_eq hF
  let f δ v := w.gain v L x + 2 * δ
  let g δ := ∑ v ∈ s, v.weight * f δ v
  suffices 0 ≤ g 0 by simpa [g,f,bonus] using this
  have cont : Continuous g := by unfold g f; fun_prop
  refine ge_of_tendsto (cont.continuousWithinAt (s := Set.Ioi 0))
    (eventually_nhdsWithin_of_forall fun δ (hd : 0 < δ) => ?_)
  by_contra! neg
  have fail := hp L x hx s (fun v h => of_not_not fun e => (hs v e).1 h) outer δ hd (f δ) neg
  -- contradict the height obstruction using the available cuts
  refine fail.frequently ?_
  simp only [not_not]
  refine (eventually_all_finset s).mpr fun v _ => ?_
  have poss : w.ask v L x < B.log L x - δ + f δ v * 1 := by
    unfold f Whole.gain
    linarith only [hd]
  filter_upwards [hc v _ _ poss] with n hn
  obtain ⟨z,hz,hz'⟩ := hn
  refine ⟨_,z,(sub_add_cancel _ _).symm,fun nz => ?_,hz'⟩
  rw [hm,hm]
  exact (Real.log_le_log (B.pos _ nz) hz).trans_eq (Real.log_exp _)
end

private lemma consistent (hp : HeightBound.Height p) (hm : Matches p B) :
    ¬ payout (B := B) (fun _ => -1) := by
  rintro ⟨X,_,_,L,x,hx,h⟩
  obtain ⟨w,hw⟩ := pay_one L hp hm hx
  obtain ⟨_,hw',h'⟩ := (hw.and h).exists
  exact (not_le.mpr (neg_neg_of_pos zero_lt_one)) (hw'.trans (h' w))

theorem regular_map {D U : Type*} [TopologicalSpace D] [TopologicalSpace U]
    [T2Space U] [MeasurableSpace D] [MeasurableSpace U]
    [BorelSpace D] [BorelSpace U]
    (μ : Measure D) [IsFiniteMeasure μ] [μ.Regular] {f : D → U} (h : Continuous f) :
    (μ.map f).Regular := by
  have : (μ.map f).InnerRegular := Measure.InnerRegular.map_of_continuous h
  infer_instance

/-- A law paying the product formula, here asked in terms of truncations. -/
structure Fund (B : ConicProfile K) where
  law : Measure (Whole B)
  [prob : IsProbabilityMeasure law]
  [regular : law.Regular]
  spin (z) : law.map (Whole.spin z) = law
  pay {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) {x} (hx : x ≠ 0) :
    ∀ᶠ s in atTop, 0 ≤ ∫ w, bonus L x s w ∂law

attribute [instance] Fund.prob Fund.regular

/- With adaptations from Stationary and PeriodBounds.FieldComparison.Ultralimits.
For the short representation code see also Schanuel.ExteriorCost.Sphere
(adapted from openai/math Apache-2.0)
and Mathlib/MeasureTheory/Integral/RieszMarkovKakutani/Real:
Copyright (c) 2024 Yoh Tanimoto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoh Tanimoto, Oliver Butterley
-/
open CompactlySupported in
theorem fund (hp : HeightBound.Height p) (hm : Matches p B) : Nonempty (Fund B) := by
  -- Dummy place to use stationary_extension
  let π (_ : Whole B) := Places.Place.arch 1
  obtain ⟨M, unit, good, shift⟩ := Places.stationary_extension π payout pay_pos add_pay
    (fun x => ⟨|(Places.Place.arch 1).log x|,pay_pos (fun _ => by simp [π])⟩)
    (consistent hp hm) Whole.spin (fun _ _ => rfl) (fun _ _ _ => Whole.spin_add ..) spin_pay
  have light {f : Whole B → ℝ} (hf : Continuous f) : Places.LogBoundedOn π f := by
    let g : C(Whole B, ℝ) := ⟨f,hf⟩
    exact ((Places.ArchLogBounded.const ‖g‖).comp _).mono_abs (fun w => g.norm_coe_le_norm w)
  -- Riesz representation gives us a law satisfying all the tests
  let Λ : C_c(Whole B, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => M f
      map_add' := fun _ _ => M.map_add _ _
      map_smul' := fun _ _ => M.map_smul _ _
      monotone' := by
        intro f g h
        rw [← sub_nonneg, ← M.map_sub]
        exact good (light (g.continuous.sub f.continuous))
          (pay_pos (fun w => sub_nonneg.mpr (h w))) }
  let μ := RealRMK.rieszMeasure Λ
  have mean {f : Whole B → ℝ} (hf : Continuous f) : ∫ w, f w ∂μ = M f :=
    RealRMK.integral_rieszMeasure Λ ⟨⟨f,hf⟩,.of_compactSpace _⟩
  have mass : IsProbabilityMeasure μ := by
    change M (fun _ => 1) = 1 at unit
    rw [← mean continuous_const,integral_const,smul_eq_mul,mul_one] at unit
    rw [isProbabilityMeasure_iff, ← ofReal_measureReal, unit, ENNReal.ofReal_one]
  refine ⟨⟨μ, fun z => ?_, ?_⟩⟩
  · have c := Whole.continuous_spin (B := B) z
    have := regular_map μ c
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    have h : Continuous (fun w => f w) := f.continuous
    rw [integral_map c.measurable.aemeasurable h.aestronglyMeasurable, mean h]
    exact (mean (h.comp c)).trans (shift z (light h))
  · intro X _ _ L x hx
    filter_upwards [bonus_pay (B := B) L hx] with s hs
    have c : Continuous (bonus (B := B) L x s) :=
      continuous_finsetSum _ fun _ _ => continuous_const.mul (Whole.continuous_gain ..)
    rw [mean c]
    exact good (light c) hs

-- Generalizing the final argument in PeriodBounds.FieldComparison.LimitLaws product_bound.
private lemma all_sales {V : Type*} {f : V → ℝ}
    (tail : ∀ᶠ v in cofinite, f v ≤ 0)
    (pay : ∀ᶠ s : Finset V in atTop, 0 ≤ ∑ v ∈ s, f v) :
    Summable f ∧ 0 ≤ ∑' v, f v := by
  let g (v) := max (f v) 0
  have sg : Summable g := summable_zero.congr_cofinite
    (tail.mono fun _ h => (max_eq_right h).symm)
  have h (v) : 0 ≤ g v - f v := sub_nonneg.mpr (le_max_left ..)
  have s : Summable (fun v => g v - f v) := by
    refine summable_of_sum_le (c := ∑' v, g v) h fun u => ?_
    obtain ⟨w,uw,a⟩ := ((eventually_ge_atTop u).and pay).exists
    refine (Finset.sum_le_sum_of_subset_of_nonneg uw (fun _ _ _ => h _)).trans ?_
    rw [Finset.sum_sub_distrib]
    exact (sub_le_self _ a).trans (sg.sum_le_tsum _ fun _ _ => le_max_right ..)
  have sf : Summable f := by simpa using sg.sub s
  exact ⟨sf, ge_of_tendsto sf.hasSum pay⟩

namespace Fund

variable (d : Fund B)

lemma expectation_spin (z : Plane) {f : Whole B → ℝ} (c : Continuous f) :
    ∫ w, f (w.spin z) ∂d.law = ∫ w, f w ∂d.law := by
  rw [← integral_map (Whole.continuous_spin z).measurable.aemeasurable c.aestronglyMeasurable,
    d.spin]

lemma int {f : Whole B → ℝ} (c : Continuous f) : Integrable f d.law :=
  c.integrable_of_hasCompactSupport (.of_compactSpace _)

variable [Finite X] [Nonempty X] (L : Layout Plane X)

def earned (x : X → K) (v : Place K) :=
  ∫ w, Whole.gain w v L x ∂d.law

def net (x : X → K) (v : Place K) :=
  v.weight * d.earned L x v

lemma earned_eq (x : X → K) (v : Place K) :
    d.earned L x v = (∫ w, Whole.ask w v L x ∂d.law) - B.log L x := by
  unfold earned Whole.gain
  rw [integral_sub (d.int (Whole.continuous_ask ..)) (integrable_const _),
    integral_const, probReal_univ, one_smul]

lemma earned_le (x : X → K) (v : Place K) {a : ℝ}
    (h : ∀ w : Whole B, w.gain v L x ≤ a) :
    d.earned L x v ≤ a := by
  simpa [earned] using integral_mono (d.int (Whole.continuous_gain ..)) (integrable_const a) h

lemma pf {x : X → K} (hx : x ≠ 0) :
    Summable (d.net L x) ∧ 0 ≤ ∑' v, d.net L x v := by
  let := Fintype.ofFinite X
  apply all_sales
  · filter_upwards [eventually_F hx] with v hv
    exact mul_nonpos_of_nonneg_of_nonpos (Place.weight_pos _).le
      (d.earned_le L x v (fun w => (w.gain_le v L hx).trans_eq (by rw [hv,Real.log_one])))
  · filter_upwards [d.pay L hx] with s hs
    unfold bonus at hs
    rw [integral_finsetSum s (fun _ _ => (d.int (Whole.continuous_gain ..)).const_mul _)] at hs
    simp only [integral_const_mul] at hs
    exact hs

end Fund

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests
