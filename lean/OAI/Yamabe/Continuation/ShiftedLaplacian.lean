module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import OAI.Yamabe.Rn.Coordinates
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.LaplacianOperators
public import OAI.Yamabe.Manifolds.Riemannian.Families
public import OAI.Yamabe.Manifolds.Bundle.MixedConnections
public import OAI.Yamabe.Manifolds.Bundle.SobolevSpace
public import OAI.Yamabe.Sobolev.Order
public import OAI.Yamabe.NormedInstances.Basic
import OAI.Yamabe.Manifolds.Bundle.SobolevConnections
import OAI.Yamabe.Sobolev.MixedAlgebra
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Bundle.TensorConnection
import OAI.Yamabe.Manifolds.LaplacianLinearity
import OAI.Yamabe.Manifolds.Riemannian.ConnectionFamilies
import OAI.Yamabe.Manifolds.SmoothWithin.PartialDerivative
import OAI.Yamabe.Continuation.FunctionalCalculus

namespace OAI

/-!
# The shifted Laplacian on Sobolev spaces

It depends smoothly on auxiliary parameters; moreover modulo compact operators it
depends only on the metric. This is general to any vector bundle, no need to assume an
invariant inner product.
-/

public section
noncomputable section

namespace Yamabe.Continuation.ResolventProbe.ShiftedLaplacian

set_option maxSynthPendingDepth 8

open Manifolds Sobolev
open scoped Yamabe.NormedInstances

venue X (Rn 4)
variable [CompactSpace X]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Shifted negative Laplacian. -/
@[expose] def D (P : VectorBundle X V) (g : Riemannian X) (A : VectorConnection X V) (a : ℝ) (u : X → V) : X → V :=
  a • u - P.laplacian g A u

/-- Its linearization (really, the operator itself). -/
def op (P : VectorBundle X V) (m : ℕ) (g : Riemannian X) (A : VectorConnection X V) (a : ℝ) :
    P.SobolevSections (m+2) →L[ℝ] P.SobolevSections m :=
  fderiv ℝ (fun u : P.SobolevSections (m+2) => P.toSobolev m (D P g A a u.val)) 0

variable {m : ℕ} [HighOrder m] {P : VectorBundle X V} {a b : ℝ}
variable {T : Type} [TopologicalSpace T] [Space T]

/-! ## Mixed regularity -/

open Bundle

private theorem one_reg (m : ℕ) [HighOrder m] : 1 + 3 ≤ m :=
  le_trans (by decide) (high_order m)

section Mix

variable {g : T → Riemannian X} {A B : T → VectorConnection X V} {u : T → X → V}

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
private theorem mix_trace {x : X} {t : T}
    (hg : Riemannian.MetricFamilyAt ⊤ g t x)
    {α : T → X → Rn 4 →L[ℝ] Rn 4 →L[ℝ] V}
    (h : ((tangentBundle X).hom ((tangentBundle X).hom P)).MixedSection ⊤ m α t x) :
    P.MixedSection ⊤ m (fun s y => Gram.trace (g s y) (α s y)) t x := by
  have htr : (((tangentBundle X).hom ((tangentBundle X).hom P)).hom P).MixedSection ⊤ m
      (fun s y => Gram.trace (g s y)) t x :=
    MixedSection.of_joint ((hg.trace (P.pull Prod.snd)).of_le le_top)
  exact htr.clm_apply h

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
private theorem mix_diffOneConn {x : X} {t : T}
    (hP : P.Regular ⊤) (hg : Riemannian.MetricFamilyAt ⊤ g t x) (hA : P.MixedConnection ⊤ m A t x) :
    ((tangentBundle X).hom P).MixedConnection ⊤ m (fun s => VectorConnection.hom (g s).leviCivita (A s)) t x := by
  have hlc : (tangentBundle X).ConnectionFamilyAt ⊤ (fun s => (g s).leviCivita) t x :=
    Riemannian.MetricFamilyWithin.cFam_leviCivitaWithin ⊤ (g := g) (hg.of_le le_top) trivial uniqueDiffOnLeaves_univ
  exact hlc.mixedConnection.hom hA (regular_tangentBundle X x) (hP x)

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
private theorem mix_codiv {x : X} {t : T}
    (hP : P.Regular ⊤) (hg : Riemannian.MetricFamilyAt ⊤ g t x) (hA : P.MixedConnection ⊤ m A t x)
    {α : T → X → Rn 4 →L[ℝ] V}
    (h : ((tangentBundle X).hom P).MixedSection ⊤ (m+1) α t x) :
    P.MixedSection ⊤ m (fun s => P.covariantDivergence (g s) (A s) (α s)) t x :=
  mix_trace hg ((mix_diffOneConn hP hg hA).covariantDerivative ((regular_tangentBundle X x).hom (hP x)) h)

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
private theorem mix_D {x : X} {t : T}
    (hP : P.Regular ⊤) (hg : Riemannian.MetricFamilyAt ⊤ g t x) (hA : P.MixedConnection ⊤ (m+1) A t x)
    (hu : P.MixedSection ⊤ (m+2) u t x) :
    P.MixedSection ⊤ m (fun s => D P (g s) (A s) a (u s)) t x :=
  ((hu.lower (show m ≤ m+2 by exact Nat.le_add_right ..)).const_smul a).sub
    (mix_codiv hP hg (hA.of_le le_rfl (Nat.le_succ m)) (hA.covariantDerivative (hP x) hu))

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
/-- Two covariant derivatives have equal principal symbols. -/
private theorem mix_covD_sub {x : X} {t : T}
    (hA : P.MixedConnection ⊤ m A t x) (hB : P.MixedConnection ⊤ m B t x)
    (hu : P.MixedSection ⊤ m u t x) :
    ((tangentBundle X).hom P).MixedSection ⊤ m
      (fun s => P.covariantDerivative (A s) (u s) - P.covariantDerivative (B s) (u s)) t x := by
  have h := hA.sub hB
  rw [ad_gl] at h
  refine MixedSectionWithin.congr (h.clm_flip.clm_apply hu) (Filter.Eventually.of_forall fun z => ?_)
  rw [Pi.sub_apply, sub_eq_iff_eq_add', covariantDerivative, covariantDerivative, ← covariantDerivativeWithin_add_conn, add_sub_cancel]

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
/-- So do codivergences, with fixed metric. -/
private theorem mix_codiv_sub {x : X} {t : T}
    (hP : P.Regular ⊤) (hg : Riemannian.MetricFamilyAt ⊤ g t x)
    (hA : P.MixedConnection ⊤ m A t x) (hB : P.MixedConnection ⊤ m B t x)
    {α : T → X → Rn 4 →L[ℝ] V}
    (h : ((tangentBundle X).hom P).MixedSection ⊤ m α t x) :
    P.MixedSection ⊤ m (fun s => P.covariantDivergence (g s) (A s) (α s) - P.covariantDivergence (g s) (B s) (α s)) t x := by
  refine MixedSectionWithin.congr (mix_trace hg (P := P)
      (mix_covD_sub (mix_diffOneConn hP hg hA) (mix_diffOneConn hP hg hB) h))
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Pi.sub_apply, Pi.sub_apply, map_sub]
  rfl

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
private theorem mix_D_sub
    (hP : P.Regular ⊤) (hg : ∀ t x, Riemannian.MetricFamilyAt ⊤ g t x)
    (hA : ∀ t x, P.MixedConnection ⊤ (m+1) A t x)
    (hB : ∀ t x, P.MixedConnection ⊤ (m+1) B t x)
    (hu : ∀ t x, P.MixedSection ⊤ (m+1) u t x)
    (t : T) (x : X) :
    P.MixedSection ⊤ m
      (fun s => D P (g s) (A s) a (u s) - D P (g s) (B s) b (u s)) t x := by
  have hA' s y := (hA s y).of_le le_rfl (Nat.le_succ m)
  have hB' s y := (hB s y).of_le le_rfl (Nat.le_succ m)
  have hdA s y := (hA' s y).covariantDerivative (hP y) (hu s y)
  have hdB s y := (hB' s y).covariantDerivative (hP y) (hu s y)
  have h₁ := mix_codiv_sub hP (hg t x) (hA' t x) (hB' t x) (hdA t x)
  have h₂ := mix_codiv hP (hg t x) (hB' t x) (mix_covD_sub (hA t x) (hB t x) (hu t x))
  have h₃ := ((hu t x).lower (Nat.le_succ m)).const_smul (a-b)
  refine MixedSectionWithin.congr (h₃.sub (h₁.add h₂)) (Filter.Eventually.of_forall fun z => ?_)
  unfold D Bundle.laplacian Bundle.laplacianWithin Bundle.covariantDivergence
  rw [Bundle.covariantDivergenceWithin_sub uniqueDiffOnLeaves_univ trivial ((hdA z.1 z.2).right (one_reg m))
    ((hdB z.1 z.2).right (one_reg m))]
  simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, covariantDerivative]
  abel

end Mix

/-! ## The operator -/

section Param

variable {g : T → Riemannian X} {A : T → VectorConnection X V}

omit [MeasurableSpace X] [BorelSpace X] in
/-- Smooth dependence. -/
theorem smoothAt_op
    (hP : P.Regular ⊤) (hg : ∀ t x, Riemannian.MetricFamilyAt ⊤ g t x)
    (hA : ∀ t x, P.MixedConnection ⊤ (m+1) A t x) (a : ℝ) (t : T) :
    SmoothAt ⊤ (fun s => op P m (g s) (A s) a) t := by
  have h : SmoothAt ⊤
      (fun z : T × P.SobolevSections (m+2) => P.toSobolev m (D P (g z.1) (A z.1) a z.2.val)) (t,0) := by
    refine ((mixedSection_iff (F := fun z : T × P.SobolevSections (m+2) =>
      D P (g z.1) (A z.1) a z.2.val) hP).mp ?_).2
    intro x
    have hg' : Riemannian.MetricFamilyAt ⊤ (fun z : T × P.SobolevSections (m+2) => g z.1) (t,0) x := by
      have hh := Bundle.SmoothFiberMetricWithin.comp
        (f := fun z : (T × P.SobolevSections (m+2)) × X => (z.1.1,z.2))
        (y := ((t,0),x)) (u := Set.univ)
        (hg t x) (smoothWithin_id.fst.fst.prodMk smoothWithin_id.snd) (fun _ _ => trivial)
      exact hh
    exact mix_D hP hg' (MixedConnection.reparam (f := Prod.fst) (hA t x) smoothAt_id.fst)
      ((smoothAt_iff_mixedSection hP).mp smoothAt_id.snd x)
  exact (h.fderiv_right (m := ⊤) le_top).comp (f := fun s => (s, (0 : P.SobolevSections (m+2))))
    (smoothAt_id.prodMk smoothAt_const)

end Param

variable {g : Riemannian X} {A B : VectorConnection X V}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] in
private theorem rf_const (hg : g.SmoothMetric ⊤) (t : T) (x : X) :
    Riemannian.MetricFamilyAt ⊤ (fun _ => g) t x := by
  have h := Bundle.SmoothFiberMetricWithin.comp (f := Prod.snd) (y := (t,x)) (u := Set.univ)
    (hg x) smoothWithin_id.snd (fun _ _ => trivial)
  exact h

omit [MeasurableSpace X] [BorelSpace X] in
/-- Since the operator is homogeneous, the linearization recovers it. -/
theorem op_val (hP : P.Regular ⊤) (hg : g.SmoothMetric ⊤) (hA : P.SobolevConnection (m+1) A)
    (u : P.SobolevSections (m+2)) :
    (op P m g A a u).val = D P g A a u.val := by
  have h (v : P.SobolevSections (m+2)) := (mixedSection_iff (F := fun v : P.SobolevSections (m+2) => D P g A a v.val) hP).mp fun x =>
    mix_D (a := a) hP (rf_const hg v x) hA.mixedConnectionWithin ((smoothAt_iff_mixedSection hP).mp smoothAt_id x)
  have hh (v : P.SobolevSections (m+2)) := val_toSobolev (h v).1.self_of_nhds
  rw [op, fderiv_homogeneous (h 0).2 _ u, hh]
  intro c v
  apply HilbertSections.val_injective
  change _ = c • (P.toSobolev m (D P g A a v.val)).val
  rw [hh, hh]
  change D P g A a (c • v.val) = _
  funext x
  unfold D Bundle.laplacian
  simp only [Pi.sub_apply, Pi.smul_apply]
  rw [Bundle.laplacianWithin_const_smul uniqueDiffOnLeaves_univ trivial, smul_sub, smul_comm a c]

omit [MeasurableSpace X] [BorelSpace X] in
/-- Compact difference, even if we vary the shift. -/
theorem compact_op_sub (hP : P.Regular ⊤) (hg : g.SmoothMetric ⊤)
    (hA : P.SobolevConnection (m+1) A) (hB : P.SobolevConnection (m+1) B) (a b : ℝ) :
    IsCompactOperator ⇑(op P m g A a - op P m g B b) := by
  let F := fun u : P.SobolevSections (m+1) => D P g A a u.val - D P g B b u.val
  have h (u : P.SobolevSections (m+1)) := (mixedSection_iff (F := F) hP).mp
    (mix_D_sub hP (rf_const hg) (fun _ _ => hA.mixedConnectionWithin) (fun _ _ => hB.mixedConnectionWithin)
      (fun _ => (smoothAt_iff_mixedSection hP).mp smoothAt_id) u)
  have heq : ⇑(op P m g A a - op P m g B b) =
      (fun u => P.toSobolev m (F u)) ∘ P.lower (m+2) (m+1) := by
    funext u
    apply HilbertSections.val_injective
    change (op P m g A a u).val - (op P m g B b u).val = _
    rw [Function.comp_apply, val_toSobolev (h _).1.self_of_nhds, op_val hP hg hA, op_val hP hg hB]
    unfold F
    rw [lower_val hP (Nat.le_succ _)]
  rw [heq]
  exact (compact_lower hP (Nat.lt_succ_self _)).continuous_comp
    (continuous_iff_continuousAt.mpr (fun u => (h u).2.continuousAt))

end Yamabe.Continuation.ResolventProbe.ShiftedLaplacian

end

end

end OAI
