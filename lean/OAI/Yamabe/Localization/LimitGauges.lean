module

public import OAI.Yamabe.Localization.BoundaryGaugeLemmas
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Monopole.OperatorNaturality
import OAI.Yamabe.Manifolds.Bundle.ConfigSlice
import OAI.Yamabe.Manifolds.Bundle.ConfigConvergence

namespace OAI

/-!
# Returning from a cloud limit to a fixed-bundle limit

After constructing a cloud extension D of the bundle and a configuration
on D, suppose g identifies D with its limiting slice locally near K. Then
one returns to the fixed bundle B for an actual limit. Indeed, any late
index gives a slice identification g(j) between B and that limit, so we
just use the gauge g followed by the inverse of that fixed g(j).
-/

set_option autoImplicit false
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Seam.Patch.BoundaryCompactness
open Manifolds Monopole Set Filter Topology

venues X E
variable {q : Equation X} {B : Bundle X SpinGaugeGroup}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ E] in
/-- Gauge covariance at a point. -/
private theorem solves_act {C : Bundle X SpinGaugeGroup} {z : Configuration X} {x : X}
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    (hC : C.Regular ⊤) (hrot : C.rotationBundle = B.rotationBundle)
    (hz : C.SmoothConfigAt ⊤ z x) (hs : q.operator C z = 0)
    {k : X → SpinGaugeGroup} (hk : C.SmoothBundleMapAt B ⊤ k x)
    (hr : ∀ y, SpinGaugeGroup.rot (k y) = 1) :
    q.operator B (C.act B k z) x = 0 := by
  rw [Equation.operator_act_apply (hq.prescription.eqv x (mem_univ _))
    ((hC _).of_le le_top) ((hB _).of_le le_top) (hk.of_le le_top)
    hrot (Eventually.of_forall hr) (Bundle.SmoothConfigWithin.of_le hz le_top), hs]
  simp

variable {I : Type} {U : Ultrafilter I} {z : I → Configuration X}
  {D : Bundle (FilterLimit U.toFilter × X) SpinGaugeGroup} {w : Configuration (FilterLimit U.toFilter × X)}

/-- Act on the slice at p. -/
private noncomputable def actSlice
    (D : Bundle (FilterLimit U.toFilter × X) SpinGaugeGroup) (B : Bundle X SpinGaugeGroup)
    (k : FilterLimit U.toFilter × X → SpinGaugeGroup) (w : Configuration (FilterLimit U.toFilter × X))
    (p : FilterLimit U.toFilter) : Configuration X :=
  (D.pull (Prod.mk p)).act B (k ∘ Prod.mk p) (w ∘ Prod.mk p)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ E] in
/-- Smooth convergence via the cloud action. -/
private theorem converges
    (hB : B.Regular ⊤) (hw : Extended U q B z D w)
    {W : Set X} (hW : IsOpen W) {k : FilterLimit U.toFilter × X → SpinGaugeGroup}
    (hk : ∀ x ∈ W, D.SmoothBundleMapAt (B.pull Prod.snd) ⊤ k (.limitPoint, x)) :
    B.ConfigConvergesOn U.toFilter ⊤ (fun i => B.act B (k ∘ Prod.mk (.at i)) (z i))
      (actSlice D B k w .limitPoint) W := by
  -- As a family this is just the slice actions.
  let C := B.pull (Prod.snd : FilterLimit U.toFilter × X → X)
  have hC : C.Regular ⊤ := hB.pull smooth_snd
  let a := FilterLimit.extend₂ (l := U.toFilter)
    (fun i => B.act B (k ∘ Prod.mk (.at i)) (z i)) (actSlice D B k w .limitPoint)
  have e (p : FilterLimit U.toFilter) (x : X) : a (p, x) = actSlice D B k w p x := by
    rcases p with _ | ⟨i⟩
    · rfl
    · unfold actSlice
      rw [hw.bun i, hw.configuration i]
      rfl
  apply Bundle.ConfigConvergesOn.of_smoothConfigAt hW
  intro x hx
  have hae : a = D.act C k w :=
    funext fun y => (e y.1 y.2).trans (D.act_slice C k w y.1 y.2).symm
  change C.SmoothConfigAt ⊤ a (.limitPoint, x)
  rw [hae]
  exact (hw.smooth _).act ((hw.good _).of_le le_top) ((hC _).of_le le_top)
    ((hk x hx).of_le le_top)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
private theorem haSlice {k : FilterLimit U.toFilter × X → SpinGaugeGroup}
    {p : FilterLimit U.toFilter} {x : X}
    (hk : D.SmoothBundleMapAt (B.pull Prod.snd) ⊤ k (p, x)) :
    (D.pull (Prod.mk p)).SmoothBundleMapAt B ⊤ (k ∘ Prod.mk p) x :=
  hk.pull (smoothAt_const.prodMk smoothAt_id)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ E] in
/-- A returning gauge k gives arrival on W. -/
private theorem arrives
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle) (hw : Extended U q B z D w)
    {W : Set X} (hW : IsOpen W) {k : FilterLimit U.toFilter × X → SpinGaugeGroup}
    (hk : ∀ᶠ p in 𝓝 (FilterLimit.limitPoint : FilterLimit U.toFilter), ∀ x ∈ W, D.SmoothBundleMapAt (B.pull Prod.snd) ⊤ k (p, x))
    (hr : ∀ a, SpinGaugeGroup.rot (k a) = 1) :
    SmoothGaugeLimit U.toFilter q B z (fun i => k ∘ Prod.mk (.at i)) (actSlice D B k w .limitPoint) W := by
  let C := D.pull (Prod.mk .limitPoint)
  have hC : C.Regular ⊤ := hw.good.pull (smooth_const.prodMk smooth_id)
  have hrot : C.rotationBundle = B.rotationBundle := by
    show D.rotationBundle.pull _ = _
    rw [hw.rot]; rfl
  have hs : C.SmoothConfig ⊤ (w ∘ Prod.mk .limitPoint) :=
    hw.smooth.slice _
  have hk₀ := hk.self_of_nhds
  refine ⟨?_, converges hB hw hW hk₀, ?_, ?_⟩
  · filter_upwards [FilterLimit.tendsto_at.eventually hk] with i hi
    refine ⟨fun x hx => ?_, fun x _ => hr _⟩
    have h := haSlice (hi x hx)
    rw [hw.bun] at h
    exact h.smoothBundleMapWithin
  · exact fun x hx => (hs x).act ((hC _).of_le le_top) ((hB _).of_le le_top)
      ((haSlice (hk₀ x hx)).of_le le_top)
  · intro x hx
    exact solves_act hB hq hC hrot (hs x) hw.solves (haSlice (hk₀ x hx)) (fun y => hr _)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ E] in
/-- Late fixed inverses give returning gauges. -/
public theorem settles
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle) (hw : Extended U q B z D w)
    {K : Set X} {g : FilterLimit U.toFilter × X → SpinGaugeGroup} {v : I → X → SpinGaugeGroup}
    (hg : Trivializes U D v K g)
    (hK : IsCompact K) :
    ∀ᶠ j in U.toFilter, RelativeGaugeLimit U q B z v K j := by
  let C := D.pull (Prod.mk .limitPoint)
  have hC : C.Regular ⊤ := hw.good.pull (smooth_const.prodMk smooth_id)
  have hC' : (C.pull (Prod.snd : FilterLimit U.toFilter × X → X)).Regular ⊤ := hC.pull smooth_snd
  -- get a neighborhood and choose any j late enough
  obtain ⟨W, hW, hKW, h⟩ :=
    FilterLimit.exists_eventually_forall_of_isCompact hK fun x hx =>
      (hg.ha x hx).eventually (hw.good _) (hC' _)
  filter_upwards [FilterLimit.tendsto_at.eventually h] with j hj
  -- return
  let vj := g ∘ Prod.mk (.at j)
  let k := fun a : FilterLimit U.toFilter × X => (vj a.2)⁻¹ * g a
  have hk : ∀ᶠ p in 𝓝 (FilterLimit.limitPoint : FilterLimit U.toFilter), ∀ x ∈ W,
      D.SmoothBundleMapAt (B.pull Prod.snd) ⊤ k (p, x) := by
    filter_upwards [h] with p hp x hx
    have hv : B.SmoothBundleMapAt C ⊤ vj x := by
      rw [← hw.bun j]
      exact haSlice (hj x hx)
    have hv' : (B.pull Prod.snd).SmoothBundleMapAt (C.pull Prod.snd) ⊤ (vj ∘ Prod.snd) (p, x) :=
      Bundle.SmoothBundleMapAt.pull (a := Prod.snd) hv smoothAt_snd
    exact hv'.inv.mul (hp x hx)
  have hr : ∀ a, SpinGaugeGroup.rot (k a) = 1 := by
    intro a
    simp [k, vj, hg.rot]
  exact ⟨W, hW, hKW, _, _, arrives hB hq hw hW hk hr,
    Eventually.of_forall fun i x _ hx => hg.boundary x hx i j⟩

end Yamabe.Localization.Seam.Patch.BoundaryCompactness

end OAI
