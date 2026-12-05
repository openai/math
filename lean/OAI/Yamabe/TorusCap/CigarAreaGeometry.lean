module

public import OAI.Yamabe.Gauge.AugmentedEquation
public import OAI.Yamabe.Dirac.LeviCivitaDef
public import OAI.Yamabe.TorusCap.DiskBundleGeometry.Gauss
import OAI.Yamabe.TorusCap.DiskBundleGeometry.Algebra
import OAI.Yamabe.TorusCap.DiskBundleGeometry.CoframeIdentities
import OAI.Yamabe.Dirac.LeviCivita
import OAI.Yamabe.Monopole.SpinFull
import OAI.Yamabe.Monopole.ConfigurationJoin
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Solder.SolderConnection
import OAI.Yamabe.Manifolds.Bundle.Curvature

namespace OAI

/-!
# Geometry for the Bochner argument on the cigar

The cap background connection combines a flat gauge connection with
the Levi-Civita connection form in a fixed global coframe. We check
smoothness, compatibility with the metric, and the curvature in both
the gauge and rotation representations.
-/

set_option autoImplicit false
public noncomputable section
namespace Yamabe.TorusCap.CigarArea
open Monopole Manifolds Gauge Dirac DiskBundle
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

abbrev base : Bundle DiskBundle SpinGaugeGroup := 1

variable (p : Slope) (A : Connection DiskBundle AdjointGaugeGroup)

abbrev frame : Solder DiskBundle E4 := DiskBundle.coframe p
abbrev connection : Connection DiskBundle SpinGaugeGroup := joinedConnection base (frame p) A
abbrev curvature (x : DiskBundle) :=
    Alternating.pull (frame p x).inverse (base.curvature (connection p A) x)
abbrev kappa (x : DiskBundle) := gauss p (radius (val x))

theorem kappa_nonneg (x : DiskBundle) : 0 ≤ kappa p x :=
  coordinate_identities.gauss_nonneg p _

theorem kappa_pos : ∃ x, 0 < kappa p x := by
  obtain ⟨r, hr, h⟩ := coordinate_identities.gauss_pos p
  refine ⟨ann p (r, 0), ?_⟩
  rw [kappa, val_ann _ _ ⟨hr.1.le, hr.2.le.trans (by norm_num)⟩, radius_markedPolar, abs_of_pos hr.1]
  exact h

theorem good_base {n : ℕ∞} : base.Regular n := Bundle.regular_one

private theorem rot_base : base.rotationBundle = 1 :=
  Bundle.push_one SpinGaugeGroup.rot

private theorem smoothSolder_rotationBundle {n : ℕ∞} : base.rotationBundle.SmoothSolder n (frame p) :=
  rot_base.symm ▸ coframe_identities.good p

theorem good_frame : Solder.Regular (base.push SpinGaugeGroup.rotRep) ⊤ (frame p) :=
  smoothSolder_rotationBundle p

theorem smooth_connection {A : Connection DiskBundle AdjointGaugeGroup}
    (hA : base.adjointGaugeBundle.SmoothConnection ⊤ A) :
    base.SmoothConnection ⊤ (connection p A) := by
  have hg : base.rotationBundle.Regular (⊤ + 1) := good_base.push SpinGaugeGroup.rot
  exact (Bundle.smoothConnection_joinConn_iff good_base).mpr ⟨
    Solder.Regular.smoothConnection_leviCivita ⊤ (smoothSolder_rotationBundle p) SO4.full hg, hA⟩

theorem lc_connection : LeviCivitaCompatible SpinGaugeGroup.rotRep (frame p) base (connection p A) :=
  leviCivitaCompatible_of_push SO4.full SpinGaugeGroup.rot good_base (smoothSolder_rotationBundle p) (push_rot_joinConn _ _)

theorem push_adj : Connection.push SpinGaugeGroup.adj (connection p A) = A :=
  push_adj_joinConn _ _

private theorem push_rot : Connection.push SpinGaugeGroup.rot (connection p A) = alpha p := by
  unfold connection joinedConnection
  rw [push_rot_joinConn, rot_base]
  exact curvature_identities.lc p

private theorem dr : SO4.gl.dLie gen01 = firstPlaneGenerator :=
  curvature_identities.dr_gen01

theorem connection_rot (x : DiskBundle) (z : Vec) :
    SpinGaugeGroup.rotRep.dLie (connection p A x z) = omega01 p (val x) z • firstPlaneGenerator := by
  change (SO4.gl.comp SpinGaugeGroup.rot).dLie _ = _
  rw [SmoothGroupHom.dLie_comp]
  change SO4.gl.dLie (Connection.push SpinGaugeGroup.rot (connection p A) x z) = _
  rw [push_rot, alpha_apply, map_smul, dr]

variable {A} (hA : base.adjointGaugeBundle.SmoothConnection ⊤ A)
include hA

private theorem curvature_image
    {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    (ρ : SpinGaugeGroup →G G) (x : DiskBundle) (v w : E4) :
    ρ.dLie (curvature p A x ![v,w]) =
      (base.push ρ).curvature (Connection.push ρ (connection p A)) x
        ![(frame p x).inverse v, (frame p x).inverse w] := by
  rw [Bundle.curvature_push ρ good_base ((smooth_connection p hA).of_le le_top)]
  have he : ![(frame p x).inverse v, (frame p x).inverse w] =
      (frame p x).inverse ∘ ![v,w] := by funext i; fin_cases i <;> rfl
  rw [he]
  rfl

theorem curvature_rot (x : DiskBundle) (v w : E4) :
    SpinGaugeGroup.rotRep.dLie (curvature p A x ![v,w]) =
      (-kappa p x * area01 v w) • firstPlaneGenerator := by
  change (SO4.gl.comp SpinGaugeGroup.rot).dLie _ = _
  rw [SmoothGroupHom.dLie_comp, ContinuousLinearMap.comp_apply, curvature_image p hA, push_rot,
    show base.push SpinGaugeGroup.rot = 1 from rot_base, curvature_identities.curvature]
  have hi := (good_frame p x).isInvertible
  unfold frame at hi ⊢
  rw [hi.self_apply_inverse, hi.self_apply_inverse, map_smul, dr]

theorem curvature_gauge (hF : base.adjointGaugeBundle.curvature A = 0) (x : DiskBundle) (v w : E4) :
    SpinGaugeGroup.adGauge.dLie (curvature p A x ![v,w]) = 0 := by
  rw [SpinGaugeGroup.adGauge, SmoothGroupHom.dLie_comp, ContinuousLinearMap.comp_apply,
    curvature_image p hA, push_adj]
  change (base.push SpinGaugeGroup.adj).curvature A = 0 at hF
  rw [hF]
  exact map_zero _

end Yamabe.TorusCap.CigarArea

end

end OAI
