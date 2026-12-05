module

public import OAI.Yamabe.Localization.BoundaryGaugeLemmas
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Uhlenbeck.GaugeStabilization
import OAI.Yamabe.Manifolds.Thickness
import OAI.Yamabe.Manifolds.BumpExistence

namespace OAI

/-!
# Stabilization, prescribed at the boundary

Given an extension and an extended gauge k on the collar, apply relative
bundle stability near a compact set. Prescribe at boundary points the gauge
k followed by the inverse of its limiting slice.
-/

set_option autoImplicit false
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Seam.Patch.BoundaryCompactness
open Manifolds Monopole Set Filter Topology

venues X E
variable [HasBoundaryCharts X ⊤]
  {I : Type} {U : Ultrafilter I}
  {q : Equation X} {B : Bundle X SpinGaugeGroup}
  {z : I → Configuration X}
  {D : Bundle (FilterLimit U.toFilter × X) SpinGaugeGroup}
  {w : Configuration (FilterLimit U.toFilter × X)}

omit [MeasurableSpace X] [BorelSpace X] [HasBoundaryCharts X ⊤] in
public theorem trivialize
    (hw : Extended U q B z D w)
    {V : Set X} (hV : IsOpen V) (hVb : ∀ x, ¬Inside x → x ∈ V)
    {k : FilterLimit U.toFilter × X → SpinGaugeGroup}
    (hk : D.GaugeOn (B.pull Prod.snd) ⊤ k (Prod.snd ⁻¹' V))
    {v : I → X → SpinGaugeGroup}
    (hkv : ∀ i x, x ∈ V → k (.at i, x) = v i x)
    {K : Set X} (hK : IsCompact K) :
    ∃ g, Trivializes U D v K g := by
  classical
  let L := {x : X | ¬Inside x}
  have hL : IsClosed L := isOpen_inside.isClosed_compl
  let C := D.pull (Prod.mk .limitPoint)
  -- prescribed gauge u
  let base : FilterLimit U.toFilter × X → FilterLimit U.toFilter × X :=
    fun p => (.limitPoint, p.2)
  let u := fun p : FilterLimit U.toFilter × X => if p.2 ∈ V then (k (base p))⁻¹ * k p else 1
  have ru (p) : SpinGaugeGroup.rot (u p) = 1 := by
    by_cases hp : p.2 ∈ V
    · rw [show u p = _ from ite_eq_left hp, map_mul, map_inv,
        hk.rotationBundle (base p) hp, hk.rotationBundle p hp, inv_mul_cancel]
    · rw [show u p = _ from ite_eq_right hp, map_one]
  have eu (x) : u (.limitPoint, x) = 1 := by simp [u, base]
  have hu (x) (hx : x ∈ V) :
      D.SmoothBundleMapAt (C.pull Prod.snd) ⊤ u (.limitPoint, x) := by
    have nh : Prod.snd ⁻¹' V ∈ 𝓝 ((.limitPoint : FilterLimit U.toFilter), x) :=
      (hV.preimage continuous_snd).mem_nhds hx
    have ha := (hk.smoothBundleMapOn (.limitPoint, x) hx).smoothBundleMapAt nh
    have ha' : (C.pull Prod.snd).SmoothBundleMapAt (B.pull Prod.snd) ⊤ (k ∘ base) (.limitPoint, x) :=
      show (D.pull base).SmoothBundleMapAt ((B.pull Prod.snd).pull base) ⊤ (k ∘ base) (.limitPoint, x)
      from Bundle.SmoothBundleMapAt.pull ha (smoothAt_const.prodMk smoothAt_snd)
    apply (ha'.inv.mul ha).congr_of_eventuallyEq
    filter_upwards [nh] with p hp using ite_eq_left (show p.2 ∈ V from hp)
  -- stabilize
  obtain ⟨g, hg, -, hgrot, hgu⟩ := Yamabe.Uhlenbeck.Compactness.stable_rel (t₀ := .limitPoint)
    hK (fun _ _ => hw.good _) hw.rot hL
    (fun x hx => hu x (hVb x hx.2)) eu ru
  refine ⟨g, ⟨hg, hgrot, ?_⟩⟩
  intro x hx i j
  have hxV := hVb x hx
  have e (a : I) : g (.at a, x) = (k (.limitPoint, x))⁻¹ * v a x := by
    rw [(hgu x hx).self_of_nhds]
    simp only [u, hxV, ↓reduceIte, base, hkv a x hxV]
  rw [e j, e i, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

end Yamabe.Localization.Seam.Patch.BoundaryCompactness

end OAI
