module

public import OAI.Yamabe.Rn.Coordinates
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.TorusCap.DiskBundle.Basic

namespace OAI

/-!
# Physical core chart

In `DiskBundle` coordinates (old cap). The tangential plane's first lattice period
includes the half-turn shift. Tangential frame `M` sends lattice coordinates
to physical coordinates. Coordinate orientation on E4 is arranged to be
positive both for disk bundle (negative disk×torus) and almost Kähler conventions.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace Yamabe.Localization.Holonomy

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances

/-- E4 coordinates in the order (normal.first, tangential.first, normal.second,
tangential.second). -/
def channels : E4 ≃L[ℝ] ℂ × (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w => (⟨w 0, w 2⟩, w 1, w 3)
      invFun := fun p => E4.mk p.1.re p.2.1 p.1.im p.2.2
      left_inv := fun w => E4.mk_coord w
      right_inv := fun _ => rfl
      map_add' := by intros; rfl
      map_smul' := by intros; refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp }

/-- Chart domain, for physical radius c. -/
def tube (c : ℝ) : Set E4 :=
  {w | ‖(channels w).1‖ < c}

/-- Disk restriction. (Junk outside disk.) -/
def clip (z : ℂ) : Disk :=
  if h : ‖z‖ ≤ 1 then ⟨z, h⟩ else ⟨0, by simp⟩

abbrev TangentialFrame := (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)

/-- Raw chart: Euclidean-normal, lattice-tangent coordinates. -/
def coreRaw (w : ℂ × (ℝ × ℝ)) : DiskBundle :=
  (clip ((AddCircle.toCircle (-w.2.1 : UnitAddCircle) : ℂ) * w.1),
    ((2 * w.2.1 : ℝ) : UnitAddCircle), w.2.2)

/-- Physical chart (extends raw chart by tangential frame). -/
def coreMap (M : TangentialFrame) (w : E4) : DiskBundle :=
  coreRaw ((channels w).1, M.symm (channels w).2)

end Yamabe.Localization.Holonomy

end

end OAI
