module
public import OAI.Yamabe.TorusCap.Hexagonal.GeometryIdentities
import OAI.Yamabe.TorusCap.HexagonalCertificate
import OAI.Yamabe.Fredholm.LinearSign
import OAI.Yamabe.Manifolds.TorusFlat
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Alternating.Wedge

namespace OAI

/-!
Collar geometry: LC in a positive parallel coframe.
-/

set_option autoImplicit false
noncomputable section
namespace Yamabe.TorusCap.Hexagonal.DiskBundleFrame
open Manifolds Filter Set
open scoped Real Topology

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Fredholm Monopole
private abbrev X := ℝ × Tor3
private abbrev U := ℝ × (Fin 3 → ℝ)
private abbrev g : Riemannian X := Solder.metric frame

private lemma cons_pos :
    LinearOrientation.Pos (LinearOrientation.prod LinearOrientation.real (LinearOrientation.standard 3)) (LinearOrientation.standard 4)
      (Fin.consLinearEquiv ℝ (fun _ : Fin 4 => ℝ)).toContinuousLinearEquiv := by
  refine ⟨(Fin.consLinearEquiv _ _).bijective, ?_⟩
  unfold LinearOrientation.real LinearOrientation.standard
  rw [LinearOrientation.prod_basis, LinearOrientation.cmap_coe, LinearOrientation.map_basis]
  congr 1
  ext i j
  cases i using Fin.addCases (m := 1) (n := 3) with
  | left i =>
    fin_cases i
    rw [Module.Basis.map_apply, LinearOrientation.basisProd_castAdd]
    change Fin.cons (α := fun _ : Fin 4 => ℝ) ((Module.Basis.singleton (Fin 1) ℝ) 0) 0 j =
      (Pi.basisFun ℝ (Fin 4)) 0 j
    cases j using Fin.cases <;> simp
  | right i =>
    rw [Module.Basis.map_apply, LinearOrientation.basisProd_natAdd]
    change Fin.cons (α := fun _ : Fin 4 => ℝ) 0 ((Pi.basisFun ℝ (Fin 3)) i) j = _
    have hi : Fin.natAdd 1 i = i.succ := Fin.ext (Nat.add_comm ..)
    rw [hi]
    cases j using Fin.cases <;> simp [Pi.single_apply, Ne.symm (Fin.succ_ne_zero _)]

private lemma frame_pos (z : X) :
    ((Orientation.prod Orientation.real threeTorusOrientation) z).Pos (LinearOrientation.coordinateOrientation 4) (frame z) := by
  have hh : LinearOrientation.Pos (LinearOrientation.standard 3) (LinearOrientation.standard 3) hex := by
    rw [LinearOrientation.pos_iff_det_pos]
    exact lt_of_lt_of_eq zero_lt_one det_hex.symm
  exact (LinearOrientation.pos_rn 4).comp (cons_pos.comp ((LinearOrientation.pos_id LinearOrientation.real).prodMap hh))

private lemma cert : FlatFrame (Orientation.prod Orientation.real threeTorusOrientation) frame :=
  .of_pos (tangentBundle_flat X) smooth_const frame_pos

private lemma cov_const {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) (x : X) :
    (1 : VectorBundle X V).covariantDerivativeWithin 0 (fun _ => v) univ x = 0 := by
  simp [Bundle.covariantDerivativeWithin, diffWithin_const]

private lemma riem_lc : g.leviCivitaWithin univ = 0 := by
  funext x
  have h : (tangentBundle X).gram.covariantDerivativeWithin 0 g univ x = 0 := by
    rw [tangentBundle_flat]
    exact cov_const _ _
  rw [Riemannian.leviCivitaWithin, h]
  simp [Riemannian.christoffel]

private lemma lc : Solder.leviCivita (1 : Bundle X SO4) frame = 0 := by
  have hz : VectorConnection.hom (0 : VectorConnection X U) (0 : VectorConnection X E4) = 0 := by
    funext x
    simp [VectorConnection.hom]
  funext x
  have hc : ((tangentBundle X).hom (1 : VectorBundle X E4)).covariantDerivativeWithin 0 frame univ x = 0 := by
    rw [tangentBundle_flat]
    exact cov_const _ _
  rw [Solder.leviCivita, Solder.leviCivitaWithin, Bundle.push_one, Solder.vectorLeviCivitaWithin, riem_lc, hz, hc]
  simp

open scoped LieCharts in
private lemma curvature_zero {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    (x : X) : (1 : Bundle X G).curvatureWithin 0 univ x = 0 := by
  have hp (y : X) :
      (1 : Bundle X G).potentialWithin ((1 : Bundle X G).frame x) 0 univ y = 0 := by
    simp [Bundle.potentialWithin, Bundle.gaugeWithin, Lie.logDerivativeWithin]
    exact diffWithin_const (1⁻¹ * 1 * 1 : G) univ y
  simp [Bundle.curvatureWithin, hp, exteriorDerivativeWithin, diffWithin_const]
  rw [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]

private lemma curvature (x) : g.curvatureWithin univ x = 0 := by
  rw [Riemannian.curvatureWithin, riem_lc, tangentBundle_flat, curvature_zero]
  simp

private lemma scalar (x) : g.scalar x = 0 := by
  simp [Riemannian.scalar, Riemannian.scalarWithin, Riemannian.ricciWithin, curvature]

public theorem geometry : GeometryIdentities where
  frame_pos := frame_pos
  orient := cert.orient
  goodVB := cert.goodVB
  good := cert.good
  metric := cert.metric
  vector z := by
    funext i
    rw [Solder.frame, frame_inverse]
    exact (congrArg frameL.symm (frameL_col i).symm).trans (frameL.symm_apply_apply _)
  riem_lc := riem_lc
  lc := lc
  curvature := curvature
  scalar := scalar

end Yamabe.TorusCap.Hexagonal.DiskBundleFrame

end
end OAI

namespace OAI

namespace Yamabe.TorusCap.Hexagonal

public theorem geometry : GeometryIdentities := DiskBundleFrame.geometry

end Yamabe.TorusCap.Hexagonal

end OAI
