module

public import OAI.Yamabe.TorusCap.ComplexAdjoint.CubicData
public import OAI.Yamabe.TorusCap.LowModes.Flag
public import OAI.Yamabe.TorusCap.TraceDecomposition
import OAI.Yamabe.TorusCap.LowModeAnalysis.MovingProjection
import OAI.Yamabe.TorusCap.ResonanceSupport

namespace OAI

/-!
# Consequences of displacement

We compute in the coefficients at the old reference, reading the sum of a
positive piece and a soft piece taken at the new reference. For each
coefficient, only one of these pieces can contribute. This controls both
the cubic on the loose boundary condition and the rejection projector for
the flag condition.
-/

set_option autoImplicit false

noncomputable section

namespace Yamabe.TorusCap.LowModeAnalysis
open Yamabe.Monopole LowModes TangentialTrace Chambers Filter Topology ModeTest
variable {c : Chamber} {r t : TorusAngles}

/-! ### Loose condition -/

private theorem axial_eq (a : Axis) (t : TorusAngles) (u : TangentialTrace) :
    (axial a).coeff t u = GaugeAlgebra.root a (axialProjection t u) := by
  rw [coeff_eq, coord_axial, coe_axialProjection]

private theorem transverse_eq (a : Axis) (t : TorusAngles) (u : TangentialTrace) :
    (transverse a).coeff t u = ComplexAdjoint.root a (transverseProjection t u) := by
  rw [coeff_eq, coord_transverse, coe_transverseProjection]

private theorem spin_eq (j : Weight) (t : TorusAngles) (u : TangentialTrace) :
    (spin j).coeff t u = (spinorProjection t u : Spinor) j := by
  rw [coeff_eq, coord_spin, coe_spinorProjection]

private theorem loose_split {u : TangentialTrace} (hn : negativeProjection t u = 0)
    (hl : longitudinalProjection t u = 0) :
    projection t .positive u + projection t .low u = u := by
  simpa only [← ofN_n, ← ofL_l, hn, hl, map_zero, add_zero] using projection_split t u

private theorem read_split (h : Close r t) {u v : TangentialTrace} (i : ModeTest)
    (hs : projection t .positive u + projection t .low v = v) :
    i.coeff r v =
      (if 0 < i.shift (t-r) then i.coeff r u else 0) + i.coeff t v := by
  calc
    _ = i.coeff r (projection t .positive u) + i.coeff r (projection t .low v) := by rw [← map_add, hs]
    _ = _ := by
      rw [coeff_pos, coeff_move_lowMode h i (u := projection t .low v) (by simp), coeff_proj_lowMode]

public theorem eventually_lowModeCubic (r : TorusAngles) :
    ∀ᶠ t in 𝓝 r, ∀ u : TangentialTrace, negativeProjection t u = 0 → longitudinalProjection t u = 0 → axialProjection t u = 0 →
      axialProjection r u = 0 ∧ lowModeCubic (transverseProjection r u) (spinorProjection r u) = lowModeCubic (transverseProjection t u) (spinorProjection t u) := by
  filter_upwards [eventually_close r] with t h
  intro u hn hl hx
  have hle (i : ModeTest) (hi : i.shift (t-r) ≤ 0) : i.coeff t u = i.coeff r u := by
    have e := read_split h i (loose_split hn hl)
    rw [ite_eq_right hi.not_gt, zero_add] at e
    exact e.symm
  have hlt (i : ModeTest) (hi : i.shift (t-r) < 0) : i.coeff r u = 0 := by
    have hw : i.weight (t-r) ≠ 0 := fun hh => hi.ne (shift_zero hh)
    rw [← hle i hi.le, coeff_move h, ite_eq_right hw]
  constructor
  · refine Subtype.ext (GaugeAlgebra.root_ext (fun a => ?_))
    rw [← axial_eq, ← hle _ le_rfl, axial_eq, hx]
    rfl
  · apply lowModeCubic_congr_support (t-r)
    · intro a ha
      rw [← transverse_eq]
      exact hlt _ ha
    · intro a ha
      rw [← transverse_eq, ← transverse_eq]
      exact hle _ ha
    · intro j hj
      rw [← spin_eq]
      exact hlt _ hj
    · intro j hj
      rw [← spin_eq, ← spin_eq]
      exact hle _ hj

/-! ### Flag condition -/

private def accept (c : Chamber) (t : TorusAngles) (u : TangentialTrace) : TangentialTrace :=
  u - reject t (rejZ t) (rejW c t) u

private theorem accept_split (c : Chamber) (t : TorusAngles) (u : TangentialTrace) :
    projection t .positive u + projection t .low (accept c t u) = accept c t u := by
  apply TangentialTrace.ext_split t <;> simp [accept]

private theorem accept_lowMode
    (h : ∀ {v}, projection t .low v = v → projection r .low v = v)
    {u : TangentialTrace} (hu : projection r .low u = u) :
    projection r .low (accept c t u) = accept c t u := by
  rw [← accept_split, map_add, ← projection_comm_lowMode, hu]
  rw [h (v := projection t .low _) (by simp)]

open scoped Classical in
private theorem coeff_accept (c : Chamber) (t : TorusAngles) (u : TangentialTrace) (i : ModeTest) :
    i.coeff t (accept c t u) = if i.Keep c t then i.coeff t u else 0 := by
  cases i with
  | axial a => simp [axial_eq, Keep, accept]
  | transverse a =>
      by_cases ha : a ∈ lows t <;>
        simp [accept, transverse_eq, root_rejZ, Keep, ha]
  | spin j =>
      by_cases hj : j ∈ t.res \ c.plus t <;>
        simp [accept, spin_eq, coeff_rejW, Keep, hj]

/-- Acceptance in old coordinates is unchanged along the chamber. -/
private theorem coeff_stable (h : Close r t) (hr : r ∈ c.cell) (ht : t ∈ c.cell)
    (u : TangentialTrace) (i : ModeTest) :
    i.coeff r (accept c t u) = i.coeff r (accept c r u) := by
  classical
  by_cases hi : i.Resonant r
  swap
  · rw [coeff_zero hi, coeff_zero hi]
  rw [read_split h i (accept_split c t u), coeff_accept c t, coeff_accept c r,
    coeff_move h]
  simp only [keep_displacement hr ht hi]
  by_cases hw : i.weight (t-r) = 0
  · simp [-map_sub, hw, shift_zero hw]
  · simp [-map_sub, hw]

private theorem ext_lowMode {u v : TangentialTrace} (hu : projection r .low u = u)
    (hv : projection r .low v = v)
    (he : ∀ i : ModeTest, i.coeff r u = i.coeff r v) :
    u = v := by
  have hx : axialProjection r u = axialProjection r v := Subtype.ext (GaugeAlgebra.root_ext (by
    intro a
    rw [← axial_eq, ← axial_eq]
    exact he _))
  have hz : transverseProjection r u = transverseProjection r v := Subtype.ext (ComplexAdjoint.ext (by
    intro a
    rw [← transverse_eq, ← transverse_eq]
    exact he _))
  have hw : spinorProjection r u = spinorProjection r v := Subtype.ext (Spinor.ext (by
    intro j
    rw [← spin_eq, ← spin_eq]
    exact he _))
  rw [← hu, ← hv, ← lowModeIncl_lowModeCoord, ← lowModeIncl_lowModeCoord,
    lowModeCoord_xyz r u, lowModeCoord_xyz r v, hx, hz, hw]

public theorem eventually_reject {r : TorusAngles} {c : Chamber} (hr : r ∈ c.cell) :
    ∀ᶠ t in 𝓝 r, t ∈ c.cell → ∀ u : TangentialTrace,
      reject t (rejZ t) (rejW c t) (projection r .low u) =
      reject r (rejZ r) (rejW c r) (projection r .low u) := by
  filter_upwards [eventually_close r] with t h
  intro ht u
  let v := projection r .low u
  have hv : projection r .low v = v := by simp [v]
  have e : accept c t v = accept c r v :=
    ext_lowMode (accept_lowMode h.sub hv) (accept_lowMode (fun hv' => hv') hv)
      (coeff_stable h hr ht v)
  exact sub_right_inj.mp e

end Yamabe.TorusCap.LowModeAnalysis

end
end OAI

namespace OAI

/-! Exact soft-mode displacement at nearby references. -/

set_option autoImplicit false

namespace Yamabe.TorusCap.TangentialTrace
open Yamabe.Monopole LowModes Chambers Filter Topology

public theorem eventually_lowModeCubic (r : TorusAngles) :
    ∀ᶠ t in 𝓝 r, ∀ u : TangentialTrace, negativeProjection t u = 0 → longitudinalProjection t u = 0 → axialProjection t u = 0 →
      axialProjection r u = 0 ∧ lowModeCubic (transverseProjection r u) (spinorProjection r u) = lowModeCubic (transverseProjection t u) (spinorProjection t u) :=
  LowModeAnalysis.eventually_lowModeCubic r

public theorem eventually_reject {r : TorusAngles} {c : Chamber} (hr : r ∈ c.cell) :
    ∀ᶠ t in 𝓝 r, t ∈ c.cell → ∀ u : TangentialTrace,
      reject t (rejZ t) (rejW c t) (projection r .low u) =
      reject r (rejZ r) (rejW c r) (projection r .low u) :=
  LowModeAnalysis.eventually_reject hr

end Yamabe.TorusCap.TangentialTrace

end OAI
