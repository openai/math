module
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Monopole.EquationPullbackDef
public import OAI.Yamabe.Monopole.Operator
import OAI.Yamabe.Monopole.DualityComponents
import OAI.Yamabe.Monopole.PrescriptionPullback
import OAI.Yamabe.Monopole.ConfigurationJoin
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Dirac.SymbolAlgebra
import OAI.Yamabe.Dirac.MatterAdjoint

namespace OAI

/-!
# Naturality of the monopole operator

This applies on germs (within any sets of unique differentiability), and separately
to the covariant derivative, Dirac operator and both components of the curvature.

* `operatorWithin_pullW`: pulling along a map of bases with invertible derivative.
* `operatorWithin_frameW`: changing frame arbitrarily (also transporting background data).
* `operatorWithin_actW`: gauge action covering identity on the rotation bundle.

The maps of bases, bundles, and bundle isomorphisms need only be C²,
the configurations C¹. The solder, rotation connection, prescription themselves
needn't have regularity here.
-/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe
open Monopole Manifolds Filter Set Topology

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type} [TopologicalSpace Y] [Space Y]
  {F : Type} [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [RegularModel X ⊤] [RegularModel Y ⊤]
variable {s : Set X} {f : X → Y} {t : Set Y} {x : X}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

namespace Monopole.Equation

section Pull

variable {B : Bundle Y SpinGaugeGroup} {q : Equation Y} {A : Connection Y AdjointGaugeGroup} {v : Y → Spinor} {z : Configuration Y}

omit [RegularModel X ⊤] [RegularModel Y ⊤] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem conn_pullW :
    (q.pullW f s).conn (Connection.pullWithin f s A) = Connection.pullWithin f s (q.conn A) := rfl

variable (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t)
include hx hs ht

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem nablaW_pullW (hf : SmoothWithin 1 f s x) (hm : MapsTo f s t)
    (hv : B.positiveSpinors.SmoothSectionWithin 1 v t (f x)) :
    (q.pullW f s).nablaW (B.pull f) (Connection.pullWithin f s A) (v ∘ f) s x =
      q.nablaW B A v t (f x) ∘L diffWithin f s x := by
  unfold nablaW
  rw [conn_pullW]
  have h := Bundle.covariantDerivativeWithin_pullWithin (A := Connection.push SpinGaugeGroup.pos (q.conn A)) hx hs ht hf hm hv
  exact h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem diracWithin_pullW (hf : SmoothWithin 1 f s x) (hm : MapsTo f s t)
    (hi : (diffWithin f s x).IsInvertible)
    (hv : B.positiveSpinors.SmoothSectionWithin 1 v t (f x)) :
    (q.pullW f s).diracWithin (B.pull f) (Connection.pullWithin f s A) (v ∘ f) s x =
      q.diracWithin B A v t (f x) := by
  change Dirac.contract _ (q.solderForm (f x) ∘L diffWithin f s x)
    ((q.pullW f s).nablaW _ _ _ s x) = _
  rw [nablaW_pullW hx hs ht hf hm hv]
  exact Dirac.contract_precomp _ hi _ _

variable (hf : SmoothWithin 2 f s x) (hm : MapsTo f s t)
  (hi : (diffWithin f s x).IsInvertible)
  (hB : B.RegularWithin 2 t (f x))
include hf hm hi hB

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem FplusWithin_pullW (hA : B.adjointGaugeBundle.SmoothConnectionWithin 1 A t (f x)) :
    (q.pullW f s).FplusWithin (B.pull f) (Connection.pullWithin f s A) s x =
      q.FplusWithin B A t (f x) := by
  change DualityComponents.plusVia (q.solderForm (f x) ∘L diffWithin f s x)
    ((B.adjointGaugeBundle.pull f).curvatureWithin (Connection.pullWithin f s A) s x) = _
  rw [Bundle.curvatureWithin_pullWithin (P := B.adjointGaugeBundle) hx hs ht hf hm (hB.push SpinGaugeGroup.adj) hA]
  exact DualityComponents.plusVia_pull hi _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem FminusWithin_pullW (hA : B.adjointGaugeBundle.SmoothConnectionWithin 1 A t (f x)) :
    (q.pullW f s).FminusWithin (B.pull f) (Connection.pullWithin f s A) s x =
      q.FminusWithin B A t (f x) := by
  change DualityComponents.minusVia (q.solderForm (f x) ∘L diffWithin f s x)
    ((B.adjointGaugeBundle.pull f).curvatureWithin (Connection.pullWithin f s A) s x) = _
  rw [Bundle.curvatureWithin_pullWithin (P := B.adjointGaugeBundle) hx hs ht hf hm (hB.push SpinGaugeGroup.adj) hA]
  exact DualityComponents.minusVia_pull hi _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem operatorWithin_pullW (hz : B.SmoothConfigWithin 1 z t (f x)) :
    (q.pullW f s).operatorWithin (B.pull f) (z.pullW f s) s x = q.operatorWithin B z t (f x) := by
  have hA : (z.pullW f s).A = Connection.pullWithin f s z.A := rfl
  have hv : (z.pullW f s).v = z.v ∘ f := rfl
  rw [operatorWithin, operatorWithin, hA, hv, FplusWithin_pullW hx hs ht hf hm hi hB hz.A,
    diracWithin_pullW hx hs ht (hf.of_le (by decide)) hm hi hz.v]
  rfl

end Pull

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem operator_pull_apply {B : Bundle Y SpinGaugeGroup} {q : Equation Y} {z : Configuration Y}
    (hf : SmoothAt 2 f x) (hi : (diff f x).IsInvertible)
    (hB : B.RegularAt 2 (f x)) (hz : B.SmoothConfigAt 1 z (f x)) :
    (q.pull f).operator (B.pull f) (z.pull f) x = q.operator B z (f x) :=
  operatorWithin_pullW (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ hf (mapsTo_univ _ _) hi hB hz

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem operator_pull {B : Bundle Y SpinGaugeGroup} {q : Equation Y} {z : Configuration Y}
    (hf : Smooth 2 f) (hi : ∀ x, (diff f x).IsInvertible)
    (hB : B.Regular 2) (hz : B.SmoothConfig 1 z) :
    (q.pull f).operator (B.pull f) (z.pull f) = q.operator B z ∘ f :=
  funext fun x => operatorWithin_pullW (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ (hf x) (mapsTo_univ _ _)
    (hi x) (hB _) (hz _)

variable {B C : Bundle X SpinGaugeGroup} {q : Equation X} {k : X → SpinGaugeGroup}

variable {r : Equation X} {A : Connection X AdjointGaugeGroup} {v : X → Spinor} {z : Configuration X}

section Background

/- Elementary identities for vertical (rotation-preserving) gauges. -/

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
theorem vertical_θ {g : SpinGaugeGroup} (h : SpinGaugeGroup.rot g = 1) :
    q.solderForm x = (SpinGaugeGroup.rotRep g).toContinuousLinearMap ∘L q.solderForm x := by
  change _ = (SO4.gl (SpinGaugeGroup.rot g)).toContinuousLinearMap ∘L _
  rw [h, map_one]
  rfl

omit [FiniteDimensional ℝ E] in
theorem vertical_α (hx : x ∈ s) (he : B.rotationBundle = C.rotationBundle)
    (hr : ∀ᶠ y in 𝓝[s] x, SpinGaugeGroup.rot (k y) = 1) :
    q.rotationConnection x = B.rotationBundle.gaugeWithin C.rotationBundle (SpinGaugeGroup.rot ∘ k) q.rotationConnection s x := by
  rw [he, Bundle.gaugeWithin_congr hx (show SpinGaugeGroup.rot ∘ k =ᶠ[_] 1 from hr) rfl, Bundle.gaugeWithin_one]

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
theorem vertical_prescription {g : SpinGaugeGroup} (h : SpinGaugeGroup.rot g = 1) :
    q.prescription x = Prescription.rotate SpinGaugeGroup.pos SpinGaugeGroup.selfDual (SpinGaugeGroup.rot g) (q.prescription x) := by
  rw [h, Prescription.rotate_one]

end Background

/- The component transformation laws apply both to frame change (with `r` equal to
`q.frameW ...` the identities on the backgrounds are rfl) and to vertical gauge action
(with `r = q` by the above lemmas). -/

section Frame
variable (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
include hx hs

variable
  (hθ : r.solderForm x = (SpinGaugeGroup.rotRep (k x)).toContinuousLinearMap ∘L q.solderForm x)
  (hα : r.rotationConnection x = B.rotationBundle.gaugeWithin C.rotationBundle (SpinGaugeGroup.rot ∘ k) q.rotationConnection s x)

section
include hα

omit [FiniteDimensional ℝ E] in
theorem conn_gaugeW (hk : B.SmoothBundleMapWithin C 1 k s x) :
    r.conn (B.adjointGaugeBundle.gaugeWithin C.adjointGaugeBundle (SpinGaugeGroup.adj ∘ k) A s) x =
      B.gaugeWithin C k (q.conn A) s x := by
  rw [conn, joinConn_apply, hα]
  exact (Bundle.gaugeWithin_joinConn hx hs hk q.rotationConnection A).symm

variable (hB : B.RegularWithin 1 s x) (hC : C.RegularWithin 1 s x)
  (hk : B.SmoothBundleMapWithin C 1 k s x) (hv : B.positiveSpinors.SmoothSectionWithin 1 v s x)
include hB hC hk hv

omit [FiniteDimensional ℝ E] in
theorem nablaW_gaugeW :
    r.nablaW C (B.adjointGaugeBundle.gaugeWithin C.adjointGaugeBundle (SpinGaugeGroup.adj ∘ k) A s)
        (fun y => SpinGaugeGroup.pos (k y) (v y)) s x =
      (SpinGaugeGroup.pos (k x)).toContinuousLinearMap ∘L q.nablaW B A v s x := by
  refine (Bundle.covariantDerivativeWithin_congr hx ?_ EventuallyEq.rfl).trans
    (Bundle.covariantDerivativeWithin_gaugeWithin hx hs (hB.push SpinGaugeGroup.pos).self (hC.push SpinGaugeGroup.pos).self
      (hk.push SpinGaugeGroup.pos) hv)
  refine Eq.trans ?_ (Bundle.gaugeWithin_push SpinGaugeGroup.pos hx hs hk (q.conn A)).symm
  exact congrArg (fun a => SpinGaugeGroup.pos.dLie ∘L a)
    (conn_gaugeW hx hs hα hk (A := A))

include hθ

omit [FiniteDimensional ℝ E] in
theorem diracWithin_gaugeW :
    r.diracWithin C (B.adjointGaugeBundle.gaugeWithin C.adjointGaugeBundle (SpinGaugeGroup.adj ∘ k) A s)
        (fun y => SpinGaugeGroup.pos (k y) (v y)) s x =
      SpinGaugeGroup.neg (k x) (q.diracWithin B A v s x) := by
  change Dirac.contract _ (r.solderForm x) (r.nablaW _ _ _ s x) = _
  rw [hθ, nablaW_gaugeW hx hs hα hB hC hk hv]
  exact Dirac.matter_adj.toEquivariantSymbol.contract_map _ _ _

end

variable (hrx : Prescription.GaugeEquivariant SpinGaugeGroup.pos SpinGaugeGroup.selfDual (q.prescription x))
  (hB : B.RegularWithin 2 s x) (hC : C.RegularWithin 2 s x) (hk : B.SmoothBundleMapWithin C 2 k s x)
include hB hC hk

include hθ in
omit [FiniteDimensional ℝ E] in
theorem FplusWithin_gaugeW (hA : B.adjointGaugeBundle.SmoothConnectionWithin 1 A s x) :
    r.FplusWithin C (B.adjointGaugeBundle.gaugeWithin C.adjointGaugeBundle (SpinGaugeGroup.adj ∘ k) A s) s x =
      SpinGaugeGroup.selfDual (k x) (q.FplusWithin B A s x) := by
  rw [FplusWithin, Solder.sd, hθ, Bundle.curvatureWithin_gaugeWithin
      (P := B.adjointGaugeBundle) (Q := C.adjointGaugeBundle) (u := SpinGaugeGroup.adj ∘ k) hx hs
      (hB.push SpinGaugeGroup.adj) (hC.push SpinGaugeGroup.adj) hA (hk.push SpinGaugeGroup.adj)]
  exact DualityComponents.plusVia_gauge (SpinGaugeGroup.rot (k x)) (SpinGaugeGroup.adGauge (k x)) _

include hθ in
omit [FiniteDimensional ℝ E] in
theorem FminusWithin_gaugeW (hA : B.adjointGaugeBundle.SmoothConnectionWithin 1 A s x) :
    r.FminusWithin C (B.adjointGaugeBundle.gaugeWithin C.adjointGaugeBundle (SpinGaugeGroup.adj ∘ k) A s) s x =
      SpinGaugeGroup.antiSelfDual (k x) (q.FminusWithin B A s x) := by
  rw [FminusWithin, Solder.asd, hθ, Bundle.curvatureWithin_gaugeWithin
      (P := B.adjointGaugeBundle) (Q := C.adjointGaugeBundle) (u := SpinGaugeGroup.adj ∘ k) hx hs
      (hB.push SpinGaugeGroup.adj) (hC.push SpinGaugeGroup.adj) hA (hk.push SpinGaugeGroup.adj)]
  exact DualityComponents.minusVia_gauge (SpinGaugeGroup.rot (k x)) (SpinGaugeGroup.adGauge (k x)) _

include hrx

include hθ hα in
omit [FiniteDimensional ℝ E] in
theorem operatorWithin_gaugeW
    (hr : r.prescription x = Prescription.rotate SpinGaugeGroup.pos SpinGaugeGroup.selfDual (SpinGaugeGroup.rot (k x)) (q.prescription x))
    (hz : B.SmoothConfigWithin 1 z s x) :
    r.operatorWithin C (B.actWithin C k z s) s x = SpinGaugeGroup.out (k x) (q.operatorWithin B z s x) := by
  rw [SpinGaugeGroup.out_apply, operatorWithin, operatorWithin]
  have h12 : (1:ℕ∞) ≤ 2 := by decide
  refine Prod.ext ?_ (diracWithin_gaugeW hx hs hθ hα
    (hB.of_le h12) (hC.of_le h12) (hk.of_le h12) hz.v)
  change _ - r.prescription x (SpinGaugeGroup.pos (k x) (z.v x)) = SpinGaugeGroup.selfDual (k x) (_ - _)
  rw [hr, hrx.rotate_apply, map_sub]
  exact congrArg (· - _) (FplusWithin_gaugeW hx hs hθ hB hC hk hz.A)

omit [FiniteDimensional ℝ E] in
/-- Covariance, simultaneously changing frame bundle. -/
theorem operatorWithin_frameW (hz : B.SmoothConfigWithin 1 z s x) :
    (q.frameW B.rotationBundle C.rotationBundle (SpinGaugeGroup.rot ∘ k) s).operatorWithin C (B.actWithin C k z s) s x =
      SpinGaugeGroup.out (k x) (q.operatorWithin B z s x) :=
  operatorWithin_gaugeW hx hs rfl rfl hrx hB hC hk rfl hz

omit [FiniteDimensional ℝ E] in
/-- Gauge covariance with the rotation bundle fixed. -/
theorem operatorWithin_actW (he : B.rotationBundle = C.rotationBundle)
    (hr : ∀ᶠ y in 𝓝[s] x, SpinGaugeGroup.rot (k y) = 1) (hz : B.SmoothConfigWithin 1 z s x) :
    q.operatorWithin C (B.actWithin C k z s) s x = SpinGaugeGroup.out (k x) (q.operatorWithin B z s x) :=
  have e := hr.self_of_nhdsWithin hx
  operatorWithin_gaugeW hx hs (vertical_θ e) (vertical_α hx he hr) hrx hB hC hk (vertical_prescription e) hz

end Frame

section Point

variable (hrx : Prescription.GaugeEquivariant SpinGaugeGroup.pos SpinGaugeGroup.selfDual (q.prescription x))
  (hB : B.RegularAt 2 x) (hC : C.RegularAt 2 x) (hk : B.SmoothBundleMapAt C 2 k x)
include hrx hB hC hk

omit [FiniteDimensional ℝ E] in
theorem operator_frame_apply (hz : B.SmoothConfigAt 1 z x) :
    (q.frame B.rotationBundle C.rotationBundle (SpinGaugeGroup.rot ∘ k)).operator C (B.act C k z) x =
      SpinGaugeGroup.out (k x) (q.operator B z x) :=
  operatorWithin_frameW (mem_univ _) uniqueDiffOnLeaves_univ hrx hB hC hk hz

omit [FiniteDimensional ℝ E] in
theorem operator_act_apply (he : B.rotationBundle = C.rotationBundle)
    (hr : ∀ᶠ y in 𝓝 x, SpinGaugeGroup.rot (k y) = 1) (hz : B.SmoothConfigAt 1 z x) :
    q.operator C (B.act C k z) x = SpinGaugeGroup.out (k x) (q.operator B z x) :=
  operatorWithin_actW (mem_univ _) uniqueDiffOnLeaves_univ hrx hB hC hk he (hr.filter_mono nhdsWithin_le_nhds) hz

end Point

section Global
variable (hq : q.RegularBackground B.rotationBundle)
  (hB : B.Regular 2) (hC : C.Regular 2) (hk : B.SmoothBundleMap C 2 k)
include hq hB hC hk

omit [FiniteDimensional ℝ E] in
theorem operator_frame (hz : B.SmoothConfig 1 z) :
    (q.frame B.rotationBundle C.rotationBundle (SpinGaugeGroup.rot ∘ k)).operator C (B.act C k z) =
      (q.operator B z).act k :=
  funext fun x => operatorWithin_frameW (mem_univ _) uniqueDiffOnLeaves_univ
    (hq.prescription.eqv _ (mem_univ _))
    (hB x) (hC x) (hk x) (hz x)

omit [FiniteDimensional ℝ E] in
theorem operator_act (he : B.rotationBundle = C.rotationBundle)
    (hr : ∀ x, SpinGaugeGroup.rot (k x) = 1) (hz : B.SmoothConfig 1 z) :
    q.operator C (B.act C k z) = (q.operator B z).act k :=
  funext fun x => operatorWithin_actW (mem_univ _) uniqueDiffOnLeaves_univ
    (hq.prescription.eqv _ (mem_univ _))
    (hB x) (hC x) (hk x) he (Eventually.of_forall hr) (hz x)

end Global

end Monopole.Equation
end Yamabe

end

end OAI
