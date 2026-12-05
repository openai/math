module

public import OAI.Yamabe.Gauge.PairEmbedding
public import OAI.Yamabe.Gauge.PairOrientation
public import OAI.Yamabe.Gauge.PairIndex
import OAI.Yamabe.Gauge.Conjugation
import OAI.Yamabe.Fredholm.ColumnStabilization
import OAI.Yamabe.Fredholm.DeterminantTransport

namespace OAI

/-!
# Canonical and natural transport of determinant orientations

From compatible augmentations and their homotopy uniqueness, we obtain for
the embedding:

* index equality;
* canonical transport of orientations;
* continuity in families;
* naturality for isomorphisms.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open Function Filter Topology

namespace Yamabe.Gauge.OperatorPair

variable {G X Y G' X' Y' W : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G']
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

variable (P : OperatorPair G X Y) (Q : OperatorPair G' X' Y')
    (h : G →L[ℝ] G') (i : X →L[ℝ] X') (j : Y →L[ℝ] Y') (r : X' →L[ℝ] W)
    (p : G' →L[ℝ] G) (B : X →L[ℝ] G) (C : X' →L[ℝ] G')

open Yamabe.Fredholm

namespace Embedding

/-- Map calculated with particular rows. -/
def viaMap : P.Orientation →ₛ Q.Orientation :=
  (P.viaRow B).trans <| (DetOrientation.map _ _ i (j.prodMap h)).trans (Q.viaRow C).symm

omit [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace G'] [CompleteSpace X']
    [CompleteSpace Y'] in
lemma viaMap_eq (o : P.Orientation) :
    DetOrientation.map _ _ i (j.prodMap h) (P.viaRow B o) = Q.viaRow C (viaMap P Q h i j B C o) := by
  rw [viaMap, SignEquiv.trans_apply, SignEquiv.trans_apply, SignEquiv.apply_symm_apply]

variable {P Q h i j r p B C} (e : P.Embedding Q h i j r p)

/-- Transport along embedding. -/
@[irreducible]
def transport (_e : P.Embedding Q h i j r p) : P.Orientation →ₛ Q.Orientation :=
  viaMap P Q h i j (pullbackRow i p Q.gaugeFixing) (adjustedRow Q r p Q.gaugeFixing)

/-! ## Continuous transport in families -/

section Family

variable {T : Type} [TopologicalSpace T]
    {Ps : T → OperatorPair G X Y} {Qs : T → OperatorPair G' X' Y'}
    {os : ∀ t, (Ps t).Orientation}
    {es : ∀ t, (Ps t).Embedding (Qs t) h i j r p}

omit [CompleteSpace W] in
/-- Compatibility of convergence via rows and determinant maps. -/
lemma cont_viaMap {Bs : T → X →L[ℝ] G} {Cs : T → X' →L[ℝ] G'}
    (bc : ∀ t, (es t).CompatibleRows (Bs t) (Cs t))
    (hb : Continuous Bs) (hc : Continuous Cs)
    (ho : orientationBundle.ContinuousSection Ps os) (hq : Continuous Qs) :
    orientationBundle.ContinuousSection Qs (fun t => viaMap (Ps t) (Qs t) h i j (Bs t) (Cs t) (os t)) := by
  intro t
  have h1 := PairOrientationLimit.via (ho t) (hb.tendsto t) (bc t).source (.of_forall fun u => (bc u).source)
  have h2 := DeterminantLimit.map h1 (OperatorPair.tendsto_augment (hq.tendsto t) (hc.tendsto t))
    tendsto_const_nhds tendsto_const_nhds (bc t).quasi (.of_forall fun u => (bc u).quasi)
  exact pairOrientationLimit_via_symm (hq.tendsto t) (es t).target (.of_forall fun u => (es u).target)
    (hc.tendsto t) (bc t).target (.of_forall fun u => (bc u).target) h2

lemma cont_transport (es : ∀ t, (Ps t).Embedding (Qs t) h i j r p)
    (ho : orientationBundle.ContinuousSection Ps os) (hq : Continuous Qs) :
    orientationBundle.ContinuousSection Qs (fun t => (es t).transport (os t)) := by
  have hf : Continuous (fun t => (Qs t).gaugeFixing) :=
    continuous_iff_continuousAt.mpr fun t =>
      (es t).target.continuousAt_gaugeFixing.comp hq.continuousAt
  simp only [transport]
  exact cont_viaMap (fun t => (es t).rows (es t).target.fix)
    (continuous_pre hf)
    (continuous_post es (continuous_L.comp hq) hf) ho hq

end Family

/-! ## Independence via affine homotopy -/

private lemma cont_const (hP : P.IsFredholm) (o : P.Orientation) :
    orientationBundle.ContinuousSection (fun _ : ℝ => P) (fun _ => o) :=
  fun _ => pairOrientationLimit_const hP _ o

omit [CompleteSpace W] in
lemma CompatibleRows.independent {e : P.Embedding Q h i j r p}
    {B' : X →L[ℝ] G} {C' : X' →L[ℝ] G'}
    (bc : e.CompatibleRows B C) (bc' : e.CompatibleRows B' C') (o : P.Orientation) :
    viaMap P Q h i j B C o = viaMap P Q h i j B' C' o := by
  -- The affine interpolation gives a continuous orientation on constant Q
  let v (t : ℝ) : Q.Orientation :=
    viaMap P Q h i j ((1 - t) • B + t • B') ((1 - t) • C + t • C') o
  have hv : orientationBundle.ContinuousSection (fun _ => Q) v :=
    cont_viaMap (bc.seg bc')
      (by fun_prop) (by fun_prop) (cont_const e.source _) continuous_const
  have he : v 0 = v 1 :=
    congrFun ((cont_const e.target (v 0)).eq hv (i := 0) rfl) 1
  simpa only [v, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] using he

lemma CompatibleRows.transport_eq {e : P.Embedding Q h i j r p}
    (bc : e.CompatibleRows B C) (o : P.Orientation) :
    DetOrientation.map _ _ i (j.prodMap h) (P.viaRow B o) = Q.viaRow C (e.transport o) := by
  rw [transport, viaMap_eq, bc.independent (e.rows e.target.fix)]

include e in
lemma index_eq : P.index = Q.index := by
  have bc := e.rows e.target.fix
  rw [← e.source.index_augment bc.source, ← e.target.index_augment bc.target]
  exact bc.quasi.index_eq

/-! ## Naturality under isomorphisms -/

variable {P₂ : OperatorPair G X Y} {Q₂ : OperatorPair G' X' Y'}
    {e} {e₂ : P₂.Embedding Q₂ h i j r p}
    {x : X ≃L[ℝ] X} {y : Y ≃L[ℝ] Y} {g : G ≃L[ℝ] G}
    {x' : X' ≃L[ℝ] X'} {y' : Y' ≃L[ℝ] Y'} {g' : G' ≃L[ℝ] G'}

lemma Step.transport_comm (s : e.Step e₂ x y g x' y' g') (o : P.Orientation) :
    e₂.transport (P.isoTransport P₂ x y g o) = Q.isoTransport Q₂ x' y' g' (e.transport o) := by
  -- Choose compatible augmentations on all four corners
  obtain ⟨B, C, bc⟩ : ∃ B C, e.CompatibleRows B C := ⟨_, _, e.rows e.target.fix⟩
  obtain ⟨B₂, C₂, bc₂, hB, hC⟩ := s.shift bc
  apply (Q₂.viaRow C₂).injective
  rw [← bc₂.transport_eq,
      s.left.isoTransport_viaRow e.source bc.source hB,
      s.right.isoTransport_viaRow e.target bc.target hC,
      ← bc.transport_eq,
      ← DetOrientation.map_comp (s.left.isQuasi_augment hB) bc₂.quasi,
      ← DetOrientation.map_comp bc.quasi (s.right.isQuasi_augment hC)]
  -- Two ways around agree
  have hx : i ∘L x = x'.toContinuousLinearMap ∘L i :=
    ContinuousLinearMap.ext s.vertX
  have hy : j.prodMap h ∘L y.toContinuousLinearMap.prodMap g =
      y'.toContinuousLinearMap.prodMap g' ∘L j.prodMap h :=
    ContinuousLinearMap.ext fun v => Prod.ext (s.vertY v.1) (s.vertG v.2)
  rw [hx, hy]

end Embedding
end Yamabe.Gauge.OperatorPair

end

end

end OAI
