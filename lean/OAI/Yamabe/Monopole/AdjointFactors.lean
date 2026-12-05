module
public import OAI.Yamabe.Monopole.SpinGaugeAdjoint
public import OAI.Yamabe.Monopole.QuaternionAd
import OAI.Yamabe.Monopole.QuaternionLieAdjoint

namespace OAI

/-!
# Individual simple adjoint representations

The adjoint action restricts to each orthogonal 3-space corresponding to
an `Sp1` node; we bundle each as an action on `ImaginaryQuaternion`.
-/

public section
noncomputable section
namespace Yamabe.Monopole
open Yamabe.Manifolds
open scoped Yamabe.NormedInstances

namespace GaugeGroup

variable (i : Fin 3)

private def rep : CoveringGaugeGroup →G (ImaginaryQuaternion ≃L[ℝ] ImaginaryQuaternion) :=
  (Lie.Ad Sp1).comp (CoveringGaugeGroup.prG i)

private theorem rep_apply (x : CoveringGaugeGroup) (v : ImaginaryQuaternion) :
    rep i x v = Sp1.ad (CoveringGaugeGroup.pr i x) v :=
  Sp1.lie_Ad_apply (CoveringGaugeGroup.pr i x) v

private theorem rep_one (x : CoveringGaugeGroup) (hx : ad (proj x) = 1) : rep i x = 1 := by
  refine DFunLike.ext _ _ (fun v => ?_)
  change rep i x v = v
  rw [rep_apply]
  calc
    _ = GaugeAlgebra.pr i (CoveringGaugeGroup.ad x (GaugeAlgebra.incl i v)) := by
      rw [CoveringGaugeGroup.pr_ad, GaugeAlgebra.pr_incl, ite_eq_left rfl]
    _ = v := by
      rw [← ad_proj, hx]
      change GaugeAlgebra.pr i (GaugeAlgebra.incl i v) = v
      rw [GaugeAlgebra.pr_incl, ite_eq_left rfl]

def adNode : GaugeGroup →G (ImaginaryQuaternion ≃L[ℝ] ImaginaryQuaternion) :=
  lift (rep i) (rep_one _ _ (by rw [proj_k1, map_one]))
    (rep_one _ _ (by rw [proj_k2, map_one]))

theorem adNode_proj (x : CoveringGaugeGroup) (v : ImaginaryQuaternion) :
    adNode i (proj x) v = Sp1.ad (CoveringGaugeGroup.pr i x) v := by
  rw [adNode, lift_proj, rep_apply]

theorem adNode_node (s : Sp1) (v : ImaginaryQuaternion) :
    adNode i (node i s) v = Sp1.ad s v := by
  rw [← proj_incl, adNode_proj, CoveringGaugeGroup.pr_incl, ite_eq_left rfl]

theorem norm_adNode (g : GaugeGroup) (v : ImaginaryQuaternion) : ‖adNode i g v‖ = ‖v‖ := by
  obtain ⟨x, rfl⟩ := proj_surjective g
  rw [adNode_proj, LinearIsometryEquiv.norm_map]

theorem pr_ad (g : GaugeGroup) (v : GaugeAlgebra) : GaugeAlgebra.pr i (ad g v) = adNode i g
    (GaugeAlgebra.pr i v) := by
  obtain ⟨x, rfl⟩ := proj_surjective g
  rw [ad_proj, adNode_proj, CoveringGaugeGroup.pr_ad]

theorem ad_incl (g : GaugeGroup) (v : ImaginaryQuaternion) :
    ad g (GaugeAlgebra.incl i v) = GaugeAlgebra.incl i (adNode i g v) := by
  obtain ⟨x, rfl⟩ := proj_surjective g
  rw [ad_proj, adNode_proj, CoveringGaugeGroup.ad_incl_vec]

theorem adNode_z : adNode i z = 1 := by
  rw [adNode, ← proj_zLift, lift_proj]
  exact rep_one _ _ (by rw [proj_zLift, ad_z])

end GaugeGroup

namespace AdjointGaugeGroup

variable (i : Fin 3)

def adNode : AdjointGaugeGroup →G (ImaginaryQuaternion ≃L[ℝ] ImaginaryQuaternion) :=
  lift (GaugeGroup.adNode i) (GaugeGroup.adNode_z i)

theorem adNode_proj (g : GaugeGroup) : adNode i (proj g) = GaugeGroup.adNode i g := by
  rw [adNode, lift_proj]

theorem norm_adNode (g : AdjointGaugeGroup) (v : ImaginaryQuaternion) : ‖adNode i g v‖ = ‖v‖ := by
  obtain ⟨x, rfl⟩ := proj_surjective g
  rw [adNode_proj, GaugeGroup.norm_adNode]

theorem pr_ad (g : AdjointGaugeGroup) (v : GaugeAlgebra) : GaugeAlgebra.pr i
    (ad g v) = adNode i g (GaugeAlgebra.pr i v) := by
  obtain ⟨x, rfl⟩ := proj_surjective g
  rw [ad_proj, adNode_proj, GaugeGroup.pr_ad]

theorem ad_incl (g : AdjointGaugeGroup) (v : ImaginaryQuaternion) :
    ad g (GaugeAlgebra.incl i v) = GaugeAlgebra.incl i (adNode i g v) := by
  obtain ⟨x, rfl⟩ := proj_surjective g
  rw [ad_proj, adNode_proj, GaugeGroup.ad_incl]

end AdjointGaugeGroup

namespace SpinGaugeGroup

variable (i : Fin 3)

@[expose] def adNode : SpinGaugeGroup →G (ImaginaryQuaternion ≃L[ℝ] ImaginaryQuaternion) :=
  (AdjointGaugeGroup.adNode i).comp adj

theorem adNode_gauge (g : GaugeGroup) : adNode i (gauge g) = GaugeGroup.adNode i g := by
  rw [adNode, SmoothGroupHom.comp_apply, adj_gauge, AdjointGaugeGroup.adNode_proj]

theorem adNode_proj (x : Spin4 × GaugeGroup) : adNode i (proj x) = GaugeGroup.adNode i x.2 := by
  rw [adNode, SmoothGroupHom.comp_apply, adj_proj, AdjointGaugeGroup.adNode_proj]

theorem norm_adNode (k : SpinGaugeGroup) (v : ImaginaryQuaternion) : ‖adNode i k v‖ = ‖v‖ :=
  AdjointGaugeGroup.norm_adNode i (adj k) v

theorem pr_adGauge (k : SpinGaugeGroup) (v : GaugeAlgebra) :
    GaugeAlgebra.pr i (adGauge k v) = adNode i k (GaugeAlgebra.pr i v) :=
  AdjointGaugeGroup.pr_ad i (adj k) v

theorem adGauge_incl (k : SpinGaugeGroup) (v : ImaginaryQuaternion) :
    adGauge k (GaugeAlgebra.incl i v) = GaugeAlgebra.incl i (adNode i k v) :=
  AdjointGaugeGroup.ad_incl i (adj k) v

end SpinGaugeGroup

end Yamabe.Monopole

end

end

end OAI
