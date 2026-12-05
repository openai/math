module

public import OAI.Yamabe.Surgery.Hardy.TransferGeometry
import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure
import OAI.Yamabe.Surgery.BlockPoint.Area
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.Alternating.Basic
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Localization.SignPlot

namespace OAI

/-!
# Lifting a sign test

The product area gives a choice of sign on the block. Evaluate the signal
with this sign and use zero outside the good domain. This gives a good
pair for the block propagation lemma, since no slit or boundary is seen
on the slices where the lemma asks for derivative control.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Yamabe.Surgery.Hardy

open Set Filter Topology MeasureTheory
open Manifolds Monopole
open scoped Yamabe.NormedInstances

venues X E
variable [Boundaryless X] [CompactSpace X]

/-! ## Lift and regularity -/

/-- Block sign choice as an axis form on the target. -/
def TransferGeometry.choice (c : TransferGeometry X) (x : BlockPoint) : Alternating E ℝ 2 :=
  Alternating.pull (diff c.q x).inverse (BlockPoint.area x)

section

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] [CompactSpace X]

theorem TransferGeometry.isInvertible (c : TransferGeometry X) {x} (hx : x ∈ c.domain) :
    (diff c.q x).IsInvertible :=
  ⟨((c.localDiffeomorphismAt hx).of_le le_top).diffEquiv, rfl⟩

theorem TransferGeometry.pull_injective (c : TransferGeometry X) {x} (hx : x ∈ c.domain) :
    Function.Injective (Alternating.pull (diff c.q x) : Alternating E ℝ 2 → _) := by
  apply Function.LeftInverse.injective (g := Alternating.pull (diff c.q x).inverse)
  intro ω
  rw [← Alternating.pull_comp,
    (c.isInvertible hx).self_comp_inverse, Alternating.pull_id]

theorem TransferGeometry.pull_choice (c : TransferGeometry X) {x} (hx : x ∈ c.domain) :
    Alternating.pull (diff c.q x) (c.choice x) = BlockPoint.area x := by
  rw [TransferGeometry.choice, ← Alternating.pull_comp,
    (c.isInvertible hx).inverse_comp_self, Alternating.pull_id]

theorem TransferGeometry.choice_mem (c : TransferGeometry X) {x} (hx : x ∈ c.domain) :
    c.choice x ∈ (c.a (c.q x)).axis := by
  obtain ⟨ω, hw, he⟩ := c.cut.area hx.1 hx.2
  rw [c.pull_injective hx ((c.pull_choice hx).trans he.symm)]
  exact hw

end

/-- A sign test on the closed target. -/
structure SignTestData (c : TransferGeometry X) where
  f : X → Alternating E ℝ 2 → ℝ
  s : X → ℝ
  e : X → ℝ
  test : Localization.SignTest c.g univ (fun x ↦ (c.a x).axis) f s e

namespace SignTestData

variable {c : TransferGeometry X} (u : SignTestData c)

def reading (x : BlockPoint) : ℝ := u.f (c.q x) (c.choice x)

def value : BlockPoint → ℝ := c.domain.indicator u.reading

def energyDensity : BlockPoint → ℝ := c.domain.indicator (u.e ∘ c.q)

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] in
theorem value_eq {x} (hx : x ∈ c.domain) : u.value x = u.reading x :=
  indicator_of_mem hx _

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] in
theorem energyDensity_eq {x} (hx : x ∈ c.domain) : u.energyDensity x = u.e (c.q x) :=
  indicator_of_mem hx _

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] [CompactSpace X] in
theorem value_sq {x} (hx : x ∈ c.domain) : u.value x ^ 2 = u.s (c.q x) := by
  rw [u.value_eq hx]
  exact u.test.sq _ trivial _ (c.choice_mem hx)

section

omit [Boundaryless X] [CompactSpace X] [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]

theorem continuous_reading : ContinuousOn u.reading c.domain := by
  intro x hx
  apply u.test.plotWithin (w := BlockPoint.area) (c.valid _) hx (c.localDiffeomorphismAt hx)
    (BlockPoint.vsm_area x)
  filter_upwards [self_mem_nhdsWithin] with y hy using c.cut.area hy.1 hy.2

theorem continuous_value : ContinuousOn u.value c.domain :=
  u.continuous_reading.congr (fun _ hx ↦ u.value_eq hx)

theorem regular {x} (hx : x ∈ interior c.domain) :
    SmoothAt 1 u.value x ∧ ∀ v,
      diff u.value x v ^ 2 ≤ Riemannian.pull c.q c.g x v v * u.energyDensity x := by
  have hn := mem_interior_iff_mem_nhds.mp hx
  have hx := interior_subset hx
  have hp : SmoothAt 1 u.reading x ∧ ∀ v,
      diff u.reading x v ^ 2 ≤ Riemannian.pull c.q c.g x v v * u.e (c.q x) := by
    apply u.test.plot (w := BlockPoint.area) trivial (c.localDiffeomorphismAt hx) (BlockPoint.vsm_area x)
    filter_upwards [hn] with y hy using c.cut.area hy.1 hy.2
  have he : u.value =ᶠ[𝓝 x] u.reading := by
    filter_upwards [hn] with y hy using u.value_eq hy
  rw [diff_congr he, u.energyDensity_eq hx]
  exact ⟨hp.1.congr_of_eventuallyEq he, hp.2⟩

theorem measurable_value : Measurable u.value := by
  classical
  exact u.continuous_reading.measurable_piecewise continuousOn_const c.measurable_domain

end

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] in
theorem measurable_energyDensity : Measurable u.energyDensity := by
  classical
  have he : ContinuousOn (u.e ∘ c.q) c.domain :=
    u.test.continuous_e.comp_continuousOn fun _ hx ↦
      (c.continuousAt hx).continuousWithinAt
  exact he.measurable_piecewise continuousOn_const c.measurable_domain

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] in
theorem energyDensity_nonneg : ∀ x, 0 ≤ u.energyDensity x :=
  indicator_nonneg (fun _ _ ↦ u.test.e_nonneg _)

omit [Boundaryless X] [CompactSpace X] [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
/-- Scaled directional estimate usable along both the pants and the bridges. -/
theorem scaled {x} (hx : x ∈ interior c.domain) {v} {b K : ℝ}
    (h : b ^ 2 * Riemannian.pull c.q c.g x v v ≤ K) :
    (b * diff u.value x v) ^ 2 ≤ K * u.energyDensity x := by
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left ((u.regular hx).2 v) (sq_nonneg b)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (u.energyDensity_nonneg _)

open Localization.Propagation

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] in
theorem bound : PairBound u.value u.energyDensity := by
  obtain ⟨K, hK⟩ := (isCompact_range
    (u.test.continuous_s.sqrt.max u.test.continuous_e)).bddAbove
  refine ⟨max K 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ c.domain
  · have h : max (Real.sqrt (u.s (c.q x))) (u.e (c.q x)) ≤ max K 0 :=
      (hK ⟨c.q x, rfl⟩).trans (le_max_left _ _)
    rw [← u.value_sq hx, Real.sqrt_sq_eq_abs, ← u.energyDensity_eq hx, max_le_iff] at h
    exact ⟨h.1, u.energyDensity_nonneg _, h.2⟩
  · rw [value, energyDensity, indicator_of_notMem hx, indicator_of_notMem hx, abs_zero]
    exact ⟨le_max_right _ _, le_rfl, le_max_right _ _⟩

/-! ## Block slices -/

def fiber (b i : Bool) (y x : Pants) : BlockPoint := BlockPoint.mk b (order i (x,y))

theorem fiber_regular (b i : Bool) (y x : Pants) :
    SmoothAt 1 (fiber b i y) x ∧ ∀ v, diff (fiber b i y) x v = order i (v,0) := by
  have hm z : SmoothAt 1 (BlockPoint.mk b) z := (BlockPoint.smooth_mk b z).of_le le_top
  have hg : SmoothAt 1 (fun _ : Pants ↦ y) x := smoothAt_const
  cases i
  · refine ⟨(hm _).comp (smoothAt_id.prodMk hg), fun v ↦ ?_⟩
    change diff (fun z ↦ BlockPoint.mk b (z,y)) x v = (v,0)
    rw [diff_left (hm (x,y)), BlockPoint.diff_mk]
    rfl
  · refine ⟨(hm _).comp (hg.prodMk smoothAt_id), fun v ↦ ?_⟩
    change diff (fun z ↦ BlockPoint.mk b (y,z)) x v = (0,v)
    rw [diff_right (hm (y,x)), BlockPoint.diff_mk]
    rfl

def slice (C : ℝ) (f e : Pants → ℝ) : Prop :=
  ∀ x ∈ interior Pants.core, SmoothAt 1 f x ∧ ∀ v,
    (x.boundary * diff f x v) ^ 2 ≤ C * e x * Pants.metric x v v

omit [Boundaryless X] [CompactSpace X] [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
theorem slice_fiber (b i : Bool) (y : Pants)
    (hm : ∀ x ∈ interior Pants.core, fiber b i y x ∈ interior c.domain) :
    slice c.C (u.value ∘ fiber b i y) (u.energyDensity ∘ fiber b i y) := by
  intro x hx
  have hs := (u.regular (hm x hx)).1
  have hd := interior_subset (hm x hx)
  have hp := c.cut.hardy hd.1 hd.2
  obtain ⟨hf,df⟩ := fiber_regular b i y x
  refine ⟨hs.comp hf, fun v ↦ ?_⟩
  rw [diff_comp hs hf, ContinuousLinearMap.comp_apply, df,
    mul_right_comm c.C, Function.comp_apply]
  apply u.scaled (hm x hx)
  cases i
  · exact hp.fst v
  · exact hp.snd v

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] in
theorem goodBlock (b : Bool) :
    GoodBlock μ (slice c.C) c.A Klein.width (u.value ∘ inc b) (u.energyDensity ∘ inc b) where
  measurable_f := u.measurable_value.comp (measurable_inc b)
  measurable_e := u.measurable_energyDensity.comp (measurable_inc b)
  bound := by
    obtain ⟨K, h⟩ := u.bound
    exact ⟨K, fun z ↦ h _⟩
  near_zero := by
    filter_upwards [c.ae_inc b] with z hz
    simp only [Function.comp_apply]
    intro hv
    have hm := interior_subset hz
    apply le_trans _ (le_mul_of_one_le_left (u.energyDensity_nonneg _) c.A_one)
    rw [u.value_sq hm, u.energyDensity_eq hm]
    apply u.test.near
    rw [← u.value_sq hm]
    calc
      _ ≤ (1/2 : ℝ) ^ 2 := sq_le_sq.mpr (hv.trans (le_abs_self _))
      _ = _ := by norm_num
  fst := by
    filter_upwards [ae_interior, ae_avoid c.cut.height_mem] with y hy hd
    exact u.slice_fiber b b y (fun _ hx ↦ c.safe b hx hy (.inl hd))
  snd := by
    have hm := (Pants.isOpen_band 0).measurableSet
    refine ⟨Pants.band 0, hm, width_le_band, (ae_restrict_iff' hm).mpr ?_⟩
    filter_upwards [ae_interior] with x hx
    intro hb
    have he (y : Pants) : inc b (x,y) = fiber b (!b) x y := by cases b <;> rfl
    simp only [Function.comp_apply, he]
    exact u.slice_fiber b (!b) x fun y hy ↦ he y ▸ c.safe b hx hy (.inr hb)

end SignTestData
end Yamabe.Surgery.Hardy

end

end

end OAI
