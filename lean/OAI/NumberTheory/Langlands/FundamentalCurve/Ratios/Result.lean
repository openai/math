module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ratios.Geometry
import OAI.NumberTheory.Langlands.FundamentalCurve.Ratios.Lex
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.Ratio
import OAI.NumberTheory.Langlands.ConcreteBasic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Convexity and barycenter part; assembling the ratios theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ratios

open ArithmeticIntersections Arith Point Set
open scoped Ac

/-!
## Positive rays of an additive submonoid generate a cone on closure
-/

section Cone

open Filter Topology Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def rays (S : AddSubmonoid E) : Set E := {z | ∃ x ∈ S, ∃ c : ℝ, 0 ≤ c ∧ c • x = z}

theorem in_rays {S : AddSubmonoid E} {x : E} (hx : x ∈ S) : x ∈ rays S :=
  ⟨_,hx,1,zero_le_one,one_smul ℝ _⟩

variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

theorem convex_rays (S : AddSubmonoid E) : Convex ℝ (closure (rays S)) := by
  intro z hz w hw a b ha hb _
  rw [← closure_closure]
  refine map_mem_closure₂ (f := fun x y => a • x + b • y)
    ((continuous_fst.const_smul a).add (continuous_snd.const_smul b)) hz hw ?_
  rintro _ ⟨x,hx,c,hc,rfl⟩ _ ⟨y,hy,d,hd,rfl⟩
  rw [smul_smul, smul_smul]
  apply mem_closure_of_tendsto
    (((tendsto_nat_floor_mul_div_atTop (mul_nonneg ha hc)).smul_const x).add
      ((tendsto_nat_floor_mul_div_atTop (mul_nonneg hb hd)).smul_const y))
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul r⁻¹, ← smul_add,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  exact ⟨_, S.add_mem (S.nsmul_mem hx _) (S.nsmul_mem hy _), _, inv_nonneg.mpr hr, rfl⟩

end Cone

/-!
## Convexity via a base of the torsion cone
-/

section Convex

variable {R : Arith} {l : R.C → ℝ}

theorem convex_ratioSet (hl : IsTorsionSize l) : Convex ℝ (ratioSet l) := by
  let S : AddSubmonoid (R.C → ℝ) := {
    carrier := {f | ∃ N, IsTorsion N ∧ (fun X => l (N ⊗ₒ X)) = f}
    zero_mem' := ⟨0, inferInstance, funext ((hl.probe 0).vanish hl.zero)⟩
    add_mem' := by
      rintro _ _ ⟨N,hN,rfl⟩ ⟨M,hM,rfl⟩
      refine ⟨bip N M, inferInstance, funext fun X => ?_⟩
      exact (hl.iso (X := bip N M ⊗ₒ X) ((tRight X).bipIso N M)).trans
        (hl.add (Y := bip (N ⊗ₒ X) (M ⊗ₒ X)) (bip.short_inl (N ⊗ₒ X) (M ⊗ₒ X)))
  }
  let A := tUnit R.C
  have unit {a} (ha : a ∈ ratioSet l) : a A = 1 :=
    ratioSet_eq_coord ha A _ (fun N _ h => (hl.ratio N h).unit)
  have sub : ratioSet l ⊆ closure (rays S) := by
    apply ratioSet_subset isClosed_closure
    intro N hN h
    refine subset_closure ⟨_,⟨N,hN,rfl⟩,_,inv_nonneg.mpr h.le,?_⟩
    funext X
    simp only [Pi.smul_apply, smul_eq_mul, ratio, div_eq_inv_mul]
  suffices back : ∀ a ∈ closure (rays S), a A = 1 → a ∈ ratioSet l by
    intro a ha b hb c d hc hd e
    apply back _ (convex_rays S (sub ha) (sub hb) hc hd e)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unit ha, unit hb, mul_one, e]
  intro a ha hu
  let f (b : R.C → ℝ) := (b A)⁻¹ • b
  have cont := _root_.continuous_apply (A := fun _ => ℝ) A
  have cf : ContinuousAt f a :=
    (cont.continuousAt.inv₀ (by rw [hu]; exact one_ne_zero)).smul continuousAt_id
  have ho : IsOpen {b : R.C → ℝ | 0 < b A} := isOpen_lt continuous_const cont
  have hau : 0 < a A := hu.symm ▸ zero_lt_one
  rw [show a = f a by simp [f,hu]]
  apply closure_mono _ (mem_closure_image cf (ho.inter_closure ⟨hau,ha⟩))
  rintro _ ⟨b,⟨h,_,⟨N,hN,rfl⟩,c,hc,rfl⟩,rfl⟩
  have e : l (N ⊗ₒ A) = l N := (hl.probe N).unit
  change 0 < c * l (N ⊗ₒ A) at h
  rw [e] at h
  have hn := pos_of_mul_pos_right h hc
  have cp := pos_of_mul_pos_left h hn.le
  refine ⟨N,⟨hN,hn⟩,?_⟩
  funext X
  simp only [f, Pi.smul_apply, smul_eq_mul, e, ← div_eq_inv_mul]
  exact (mul_div_mul_left _ _ cp.ne').symm

end Convex

/-!
## A separating probability

Positive cone Hahn–Banach and Riesz for a negative-closed additive monoid
of observables avoiding strict positivity.
-/

section Separate

open Set MeasureTheory
open scoped CompactlySupported

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]

omit [T2Space X] in
private theorem dual (S : AddSubmonoid C(X,ℝ)) (avoid : ∀ f ∈ S, ∃ x, f x ≤ 0) :
    ∃ L : C(X,ℝ) →ₗ[ℝ] ℝ, L 1 = 1 ∧ ∀ f ∈ S, L f ≤ 0 := by
  have notMem : 1 ∉ closure (rays S) := by
    intro h
    have ho : IsOpen {f : C(X,ℝ) | MapsTo f univ (Ioi 0)} :=
      ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Ioi
    obtain ⟨_,pos,f,hf,c,hc,rfl⟩ := mem_closure_iff_nhds.mp h _
      (ho.mem_nhds (fun _ _ => (zero_lt_one (α := ℝ))))
    obtain ⟨x,hx⟩ := avoid f hf
    exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hc hx) (pos (mem_univ x))
  obtain ⟨L,r,h,hr⟩ := geometric_hahn_banach_closed_point (convex_rays S)
    isClosed_closure notMem
  have rpos : 0 < r := by simpa using h 0 (subset_closure (in_rays S.zero_mem))
  have pos := rpos.trans hr
  refine ⟨(L 1)⁻¹ • L.toLinearMap, inv_mul_cancel₀ pos.ne', ?_⟩
  intro f hf
  apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr pos.le)
  change L f ≤ 0
  by_contra! high
  have e := h _ (subset_closure ⟨f,hf,r / L f,div_nonneg rpos.le high.le,rfl⟩)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ high.ne'] at e
  exact lt_irrefl _ e

theorem probability [MeasurableSpace X] [BorelSpace X] (S : AddSubmonoid C(X,ℝ))
    (hS : ∀ f : C(X,ℝ), (∀ x, f x ≤ 0) → f ∈ S)
    (avoid : ∀ f ∈ S, ∃ x, f x ≤ 0) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ f ∈ S, ∫ x, f x ∂μ ≤ 0 := by
  obtain ⟨L,h1,h⟩ := dual S avoid
  let Λ : (X →C_c ℝ) →ₚ[ℝ] ℝ := {
    toFun f := L f.toContinuousMap
    map_add' f g := L.map_add f.toContinuousMap g.toContinuousMap
    map_smul' r f := L.map_smul r f.toContinuousMap
    monotone' := by
      intro f g le
      change L f.toContinuousMap ≤ L g.toContinuousMap
      rw [← sub_nonpos, ← map_sub]
      exact h _ (hS _ fun x => sub_nonpos.mpr (le x))
  }
  let μ := RealRMK.rieszMeasure Λ
  have e (f : C(X,ℝ)) : ∫ x, f x ∂μ = L f :=
    RealRMK.integral_rieszMeasure Λ ⟨f, .of_compactSpace _⟩
  refine ⟨μ, ⟨?_⟩, inferInstance, fun f hf => (e f).trans_le (h f hf)⟩
  exact (ENNReal.toReal_eq_one_iff _).mp (by simpa [h1, Measure.real] using e 1)

end Separate

/-!
## Barycenters lie in compact convex sets
-/

section Integrate

open MeasureTheory Filter Topology

theorem integral_mem {I X : Type*} {K : Set (I → ℝ)} [MeasurableSpace X]
    (hc : IsCompact K) (hv : Convex ℝ K)
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → I → ℝ}
    (hi : ∀ i, Integrable (fun x => f x i) μ)
    (hae : ∀ᵐ x ∂μ, f x ∈ K) :
    (fun i => ∫ x, f x i ∂μ) ∈ K := by
  classical
  have pick (s : Finset I) : ∃ a ∈ K, ∀ i ∈ s, a i = ∫ x, f x i ∂μ := by
    let p : (I → ℝ) →ₗ[ℝ] (s → ℝ) := LinearMap.pi fun i => LinearMap.proj i.val
    have cp : Continuous p := continuous_pi fun i => _root_.continuous_apply i.val
    have hi' (i : s) : Integrable (fun x => p (f x) i) μ := hi i.val
    obtain ⟨a,h,e⟩ := (hv.linear_image p).integral_mem (hc.image cp).isClosed
      (hae.mono fun x hx => mem_image_of_mem _ hx) (integrable_pi_iff.mpr hi')
    exact ⟨a, h, fun i h => (congrFun e ⟨i,h⟩).trans (eval_integral hi' _)⟩
  choose a ha e using pick
  refine hc.isClosed.mem_of_tendsto (f := a) (b := atTop)
    (tendsto_pi_nhds.mpr fun i => ?_) (Eventually.of_forall ha)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({i} : Finset I)] with s hs
  exact (e s i (hs (Finset.mem_singleton_self _))).symm

theorem coord_integrable [HavePointCore] {R : Arith}
    [MeasurableSpace (Point R)] [BorelSpace (Point R)]
    (μ : Measure (Point R)) [IsProbabilityMeasure μ] (X : R.C) :
    Integrable (fun x => x.coord X) μ :=
  (Point.continuous_apply X).integrable_of_hasCompactSupport (.of_compactSpace _)

end Integrate

/-!
## Every ratio is dominated; maximal ratios are barycenters
-/

section Dominate

open MeasureTheory Filter

variable [HavePointCore] {R : Arith} [MeasurableSpace (Point R)] [BorelSpace (Point R)]

/-- Separation as a no-arbitrage criterion on continuous functions.
Positive integral sums of coordinates need no separate treatment because of direct sums. -/
theorem dominated {a : R.C → ℝ} (ha : a ∈ D R) :
    ∃ μ : Measure (Point R), IsProbabilityMeasure μ ∧ μ.Regular ∧ a ≤ bar μ := by
  let S : AddSubmonoid C(Point R,ℝ) := {
    carrier := {f | ∃ X, ∀ x, f x ≤ a X - x X}
    zero_mem' := ⟨0, fun x => by rw [ratio_zero (degree R) ha, x.zero, sub_self]; exact le_rfl⟩
    add_mem' := by
      rintro f g ⟨X,hf⟩ ⟨Y,hg⟩
      exact ⟨bip X Y, fun x => by
        rw [ratio_bip (degree R) ha, x.bip, add_sub_add_comm]
        exact add_le_add (hf _) (hg _)⟩
  }
  have neg (f : C(Point R,ℝ)) (h : ∀ x, f x ≤ 0) : f ∈ S :=
    ⟨0, fun x => by rw [ratio_zero (degree R) ha, x.zero, sub_self]; exact h x⟩
  have avoid (f : C(Point R,ℝ)) (hf : f ∈ S) : ∃ x, f x ≤ 0 := by
    obtain ⟨X,h⟩ := hf
    obtain ⟨x,-,hx⟩ := exists_ratio_peak (degree R) ⟨a, ha⟩ X
    exact ⟨x, (h x).trans (sub_nonpos.mpr (hx a ha))⟩
  obtain ⟨μ,hμ,rμ,h⟩ := probability S neg avoid
  refine ⟨μ, hμ, rμ, fun X => ?_⟩
  have le : ∫ x, a X - x.coord X ∂μ ≤ 0 :=
    h ⟨_,continuous_const.sub (Point.continuous_apply X)⟩ ⟨X, fun _ => le_rfl⟩
  rw [integral_sub (integrable_const _) (coord_integrable μ X),
    integral_const, probReal_univ, one_smul] at le
  exact sub_nonpos.mp le

namespace Scene

variable (s : Scene R)
include s

theorem moved (μ : Measure (Point R)) [IsProbabilityMeasure μ]
    (y : Point R) (hy : ¬ y.IsGeneric) :
    (fun X => bar μ X + μ.real {generic R} * (y X - generic R X)) ∈ D R := by
  let S : Set (Point R) := {generic R}
  have hs : MeasurableSet S := measurableSet_singleton _
  let fee (X : R.C) := S.indicator (fun _ => y X - generic R X)
  have hi (X) : Integrable (fee X) μ := (integrable_const _).indicator hs
  let f (x : Point R) (X : R.C) := x X + fee X x
  have hf (x) : f x ∈ D R := by
    by_cases h : x ∈ S
    · cases show x = generic R from h
      have e : f (generic R) = y.coord := by
        funext X
        simp only [f, fee, indicator_of_mem h, add_sub_cancel]
      rw [e]
      exact s.mem y hy
    · have e : f x = x.coord := by
        funext X
        simp only [f, fee, indicator_of_notMem h, add_zero]
      rw [e]
      exact s.mem x (isGeneric_iff.not.mpr h)
  have h := integral_mem (HavePointCore.compact_ratioSet (degree R)) (convex_ratioSet (degree R))
    (f := f) (fun X => (coord_integrable μ X).add (hi X)) (Eventually.of_forall hf)
  have e X : ∫ x, f x X ∂μ = bar μ X + μ.real S * (y X - generic R X) := by
    rw [show (fun x => f x X) = (fun x => x.coord X + fee X x) by rfl,
      integral_add (coord_integrable μ X) (hi X), integral_indicator_const _ hs]
    rfl
  exact funext e ▸ h

theorem represent {a : R.C → ℝ} (ha : a ∈ Maxima R) :
    ∃ μ : Measure (Point R), IsProbabilityMeasure μ ∧ μ.Regular ∧
      μ {generic R} = 0 ∧ bar μ = a := by
  obtain ⟨μ,hμ,rμ,h⟩ := dominated ha.1
  obtain ⟨y,hy⟩ := s.inhabited
  have le : bar μ ≤ fun X => bar μ X + μ.real {generic R} * (y X - generic R X) :=
    fun X => le_add_of_nonneg_right (mul_nonneg measureReal_nonneg (sub_nonneg.mpr (y.rk_le X)))
  have back := ha.2 (s.moved μ y hy) (h.trans le)
  refine ⟨μ, hμ, rμ, ?_, le_antisymm (le.trans back) h⟩
  by_contra hz
  have pos : 0 < μ.real {generic R} := ENNReal.toReal_pos hz (measure_ne_top _ _)
  apply hy
  intro X
  have e := (back X).trans (h X)
  have hp : y X ≤ generic R X := sub_nonpos.mp <|
    nonpos_of_mul_nonpos_right ((add_le_iff_nonpos_right _).mp e) pos
  exact le_antisymm hp (y.rk_le X)

theorem bar_mem {μ : Measure (Point R)} [IsProbabilityMeasure μ] (hm : μ {generic R} = 0) :
    bar μ ∈ D R := by
  obtain ⟨y,hy⟩ := s.inhabited
  simpa [Measure.real_def, hm] using s.moved μ y hy

end Scene

end Dominate

/-!
## Tests compare measures
-/

section Compare

namespace Scene

open MeasureTheory Filter

variable [HavePointCore] {R : Arith} [MeasurableSpace (Point R)] [BorelSpace (Point R)]
  (s : Scene R) {μ ν : Measure (Point R)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
include s

private theorem compare_sets (le : bar μ ≤ bar ν) {K U : Set (Point R)}
    (hK : IsCompact K) (hn : generic R ∉ K) (ho : IsOpen U) (hs : K ⊆ U) :
    μ K ≤ ν U := by
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change μ.real K ≤ ν.real U
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨X,r,hr,h1,h,l⟩ := s.test hK hn ho hs (ε/2) (half_pos he)
  have ik := (integrable_const (μ := μ) (1 : ℝ)).indicator hK.measurableSet
  have iu := (integrable_const (μ := ν) (1 : ℝ)).indicator ho.measurableSet
  have lo := integral_mono (ik.sub (integrable_const (ε/2))) ((coord_integrable μ X).div_const r)
    (fun x => by
      dsimp only [Pi.sub_apply]
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact h x hx
      rw [indicator_of_notMem hx]
      exact (sub_nonpos.mpr (half_pos he).le).trans (div_nonneg (x.nonneg X) hr.le))
  have hi := integral_mono ((coord_integrable ν X).div_const r) (iu.add (integrable_const (ε/2)))
    (fun x => by
      dsimp only [Pi.add_apply]
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        exact (h1 x).trans (le_add_of_nonneg_right (half_pos he).le)
      rw [indicator_of_notMem hx, zero_add]
      exact l x hx)
  rw [integral_sub' ik (integrable_const _), integral_indicator_const _ hK.measurableSet,
    smul_eq_mul, mul_one, integral_const, probReal_univ, one_smul, integral_div] at lo
  rw [integral_add' iu (integrable_const _), integral_indicator_const _ ho.measurableSet,
    smul_eq_mul, mul_one, integral_const, probReal_univ, one_smul, integral_div] at hi
  linarith only [lo.trans ((div_le_div_of_nonneg_right (le X) hr.le).trans hi)]

theorem compare [μ.Regular] [ν.Regular] (hm : μ {generic R} = 0) (le : bar μ ≤ bar ν) :
    μ = ν := by
  apply Measure.eq_of_le_of_isProbabilityMeasure
  apply Measure.le_iff'.mpr
  intro A
  rw [A.measure_eq_iInf_isOpen ν]
  refine le_iInf₂ fun U hu => le_iInf fun ho => (measure_mono hu).trans ?_
  rw [← measure_sdiff_null hm, (ho.sdiff isClosed_singleton).measure_eq_iSup_isCompact μ]
  exact iSup₂_le fun K hs => iSup_le fun hK =>
    s.compare_sets le hK (fun h => (hs h).2 rfl) ho (hs.trans sdiff_subset)

end Scene

end Compare

/-!
## Order peaks and extremality
-/

section Extreme

variable {I : Type*} {K : Set (I → ℝ)} {p : I → ℝ}

theorem maximal_face (hc : Convex ℝ K) : IsExtreme ℝ K {p | Maximal (· ∈ K) p} := by
  rw [isExtreme_iff]
  refine ⟨fun _ hm => hm.1, ?_⟩
  rintro x hx y hy _ hm ⟨a,b,ha,hb,e,rfl⟩
  refine ⟨hx, ?_⟩
  intro z hz le i
  have h := hm.2 (hc hz hy ha.le hb.le e)
    (fun j => add_le_add_left (mul_le_mul_of_nonneg_left (le j) ha.le) _) i
  exact le_of_mul_le_mul_left (le_of_add_le_add_right h) ha

theorem peak_extreme (hp : IsPeak K p) : p ∈ K.extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨hp.mem, ?_⟩
  rintro x hx y hy ⟨a,b,ha,hb,e,rfl⟩
  funext i
  exact mul_left_cancel₀ ha.ne' (hp.eq_of_avg hx hy ha.le hb.le
    (fun _ => by rw [e, one_mul]; rfl) i).1

theorem peak_of_extreme (hc : Convex ℝ K) (hm : Maximal (· ∈ K) p)
    (he : p ∈ K.extremePoints ℝ) : IsPeak K p := by
  refine ⟨hm.1, ?_⟩
  intro x y hx hy a b ha hb h i
  have one (z) (hz : z ∈ K) (c : ℝ) (hc : 0 ≤ c) (h : ∀ j, c * p j ≤ c * z j) :
      c * z i = c * p i := by
    rcases hc.eq_or_lt with rfl | hc
    · simp
    have le : p ≤ z := fun j => le_of_mul_le_mul_left (h j) hc
    rw [le_antisymm le (hm.2 hz le)]
  rcases ha.eq_or_lt with rfl | ha
  · exact ⟨by simp, one _ hy _ hb (by simpa using h)⟩
  rcases hb.eq_or_lt with rfl | hb
  · exact ⟨one _ hx _ ha.le (by simpa using h), by simp⟩
  have pos := add_pos ha hb
  have le : p ≤ (a / (a+b)) • x + (b / (a+b)) • y := by
    intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    rw [mul_comm (p j)]
    exact h j
  have ha' := div_pos ha pos
  have hb' := div_pos hb pos
  have sum : a / (a+b) + b / (a+b) = 1 := by rw [← add_div, div_self pos.ne']
  have eq := le_antisymm (hm.2 (hc hx hy ha'.le hb'.le sum) le) le
  obtain ⟨rfl,rfl⟩ := (mem_extremePoints.mp he).2 x hx y hy ⟨_,_,ha',hb',sum,eq⟩
  exact ⟨rfl,rfl⟩

end Extreme

/-!
## Ratio geometry: assembly
-/

section Result

namespace Scene

open MeasureTheory Filter Topology

variable [HavePointCore] {R : Arith} (s : Scene R)

section Measure
variable [MeasurableSpace (Point R)] [BorelSpace (Point R)]

include s in
theorem bary : Bary R where
  integrable := coord_integrable
  max_iff a := by
    refine ⟨fun h => s.represent h, ?_⟩
    rintro ⟨μ,hμ,rμ,hm,rfl⟩
    refine ⟨s.bar_mem hm, fun b hb le => ?_⟩
    obtain ⟨ν,hν,rν,le'⟩ := dominated hb
    rwa [s.compare hm (le.trans le')]
  unique h e := s.compare h (le_of_eq e)

private theorem bar_point (μ : Measure (Point R)) [IsProbabilityMeasure μ]
    (h : ∀ X, bar μ (X ⊗ₒ X) = bar μ X ^ 2) : bar μ ∈ range Point.coord := by
  refine (isCompact_range Point.embedding.continuous).isClosed.mem_of_tendsto
    (f := Point.coord) (b := ae μ)
    (tendsto_pi_nhds.mpr fun X => ?_) (Eventually.of_forall mem_range_self)
  let b := bar μ X
  let f (x : Point R) := x (X ⊗ₒ X) + b^2 - (2*b)*x X
  have ef x : f x = (x X - b)^2 := by dsimp only [f]; rw [x.tensor]; ring
  have nf : 0 ≤ f := fun x => (ef x).symm ▸ sq_nonneg _
  have iu := (coord_integrable μ (X ⊗ₒ X)).add (integrable_const (b^2))
  have iv := (coord_integrable μ X).const_mul (2*b)
  have ae : f =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg nf (iu.sub iv)).mp
    unfold f
    rw [integral_sub (by exact iu) iv, integral_add (coord_integrable μ _) (integrable_const _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    change bar μ _ + b^2 - _ * b = 0
    rw [h]
    dsimp only [b]
    ring
  refine tendsto_const_nhds.congr' (ae.mono fun x hx => ?_)
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp ((ef x).symm.trans hx))).symm

end Measure

include s

theorem geometry : Geometry R := by
  have hc := convex_ratioSet (degree R)
  have ext (a : R.C → ℝ) :
      a ∈ Maxima R ∧ a ∈ (D R).extremePoints ℝ ↔ Nongeneric a := by
    rw [← s.peak_iff]
    exact ⟨fun h => peak_of_extreme hc h.1 h.2,
      fun h => ⟨peak_maximal h, peak_extreme h⟩⟩
  refine {
    convex := hc
    winner := winner (degree R) s.nonempty
    wins_iff := s.wins_iff
    bary := s.bary
    extreme := ext
    extreme' := ?_
    square := ?_
  }
  · intro a
    have e : IsExtreme ℝ (D R) (Maxima R) := maximal_face hc
    rw [e.extremePoints_eq]
    exact ext a
  · intro a
    constructor
    · rintro ⟨ha,h⟩
      borelize (Point R)
      obtain ⟨μ,hμ,-,-,rfl⟩ := s.represent ha
      obtain ⟨x,e⟩ := bar_point μ h
      exact ⟨x, s.not_generic (by rwa [e]), e⟩
    · intro h
      refine ⟨((ext a).mpr h).1, ?_⟩
      obtain ⟨x,-,rfl⟩ := h
      intro X
      rw [x.tensor, pow_two]

end Scene

end Result

end OAI.NumberTheory.Langlands.FundamentalCurve.Ratios
