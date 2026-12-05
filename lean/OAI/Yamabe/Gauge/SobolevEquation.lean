module
public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.Gauge.LowerOrder
public import OAI.Yamabe.Gauge.SobolevOperator
public import OAI.Yamabe.Manifolds.Bundle.MixedConfigs
public import OAI.Yamabe.Gauge.ConfigurationAction
public import OAI.Yamabe.Monopole.FamilyDef
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import OAI.Yamabe.Monopole.EquationAlgebra
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Monopole.Families
import OAI.Yamabe.Monopole.Background
import OAI.Yamabe.Monopole.OperatorNaturality
import OAI.Yamabe.Monopole.EquationRegular
import OAI.Yamabe.Gauge.SmoothAugmentation
import OAI.Yamabe.Gauge.SobolevAugmentation
import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs
import OAI.Yamabe.Gauge.SmoothGauges
import OAI.Yamabe.Elliptic.SobolevOperator
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import OAI.Yamabe.Manifolds.Bundle.SobolevFamilies
import OAI.Yamabe.Manifolds.Bundle.SmoothConnections
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.Bundle.NonlinearMaps

namespace OAI

/-!
# Monopole equation on Sobolev spaces

Global mapping properties, equivariance and derivative.
-/

public noncomputable section

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Gauge
open Yamabe.Manifolds Yamabe.Sobolev Yamabe.Monopole
open scoped Yamabe.NormedInstances

/-! ## Two general lemmas -/

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Identify the derivative into a section space via evaluation. -/
private lemma fderiv_val {X : Type} {p : (X → F) → Prop} [HasHilbertTopology p]
    {f : E → HilbertSections p} {x v : E} (hf : DifferentiableAt ℝ f x)
    {w : X → F} (hw : ∀ t, HasDerivAt (fun s : ℝ => f (x + s • v) t) (w t) 0) :
    (fderiv ℝ f x v).val = w := by
  funext t
  let L : HilbertSections p →L[ℝ] F := HilbertSections.eval t
  have hd : HasLineDerivAt ℝ (L ∘ f) (L (fderiv ℝ f x v)) x v :=
    (L.hasFDerivAt.comp x hf.hasFDerivAt).hasLineDerivAt v
  exact HasDerivAt.unique hd (hw t)

/-- If the nonlinear remainder factors through a compact operator,
the derivative differs from the principal part by a compact operator. -/
private lemma compact_of_remainder {f : E → F} {D : E →L[ℝ] F}
    {r : E → G} {K : G →L[ℝ] F} {x : E}
    (hf : DifferentiableAt ℝ f x) (hr : DifferentiableAt ℝ r x)
    (hK : IsCompactOperator ⇑K)
    (he : ∀ y, f y - D y = K (r y)) :
    IsCompactOperator ⇑(fderiv ℝ f x - D) := by
  have h : HasFDerivAt (fun y => f y - D y) (fderiv ℝ f x - D) x :=
    hf.hasFDerivAt.sub D.hasFDerivAt
  rw [show (fun y => f y - D y) = K ∘ r from funext he] at h
  rw [h.unique (K.hasFDerivAt.comp x hr.hasFDerivAt)]
  exact hK.comp_clm _

end

sobModels X E
variable [CompactSpace X]
variable (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)]
variable (m : ℕ) [HighOrder m]
variable {T : Type} [TopologicalSpace T] [Space T]

/-!
## Local Sobolev regularity of the monopole equation

Semilinearity: after subtracting a linear principal operator at any smooth
reference connection, the residual maps mixed Sobolev germs to mixed
Sobolev germs **of the same order**, even as the equation and reference
connection vary in smooth families.

We use smooth families with *global* regularity throughout. Thus only
the input fields are germ-local.
-/

section

open Filter Set Topology

omit [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DimensionLEFour E]
    [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤]
    [CompactSpace X] in
private lemma bundle_good : B.Regular ⊤ := Fact.out

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [CompactSpace X] in
private lemma config_good : B.configDifferences.Regular ⊤ := (bundle_good B).configDifferences

omit [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DimensionLEFour E]
    [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤]
    [CompactSpace X] in
private lemma out_good : B.equationTarget.Regular ⊤ := (bundle_good B).push SpinGaugeGroup.out

omit [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DimensionLEFour E]
    [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤]
    [CompactSpace X] in
private lemma rot_good : B.rotationBundle.Regular ⊤ := (bundle_good B).push SpinGaugeGroup.rot

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] in
private lemma diff_rx {q : Equation X} (hq : q.RegularBackground B.rotationBundle) (p : X) :
    Differentiable ℝ (q.prescription p) :=
  Equation.RegularBackgroundOn.differentiable_prescription hq (Bundle.regularOn_univ.mpr (rot_good B)) (mem_univ p)

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Fact (B.Regular ⊤)] in
private lemma theta_solder {q : Equation X} (hq : q.RegularBackground B.rotationBundle) :
    B.rotationBundle.SmoothSolder ⊤ q.solderForm :=
  fun p => hq.solder p (mem_univ p)

variable {q : T → Equation X} {A : T → Connection X AdjointGaugeGroup}
  {n : ℕ∞} {c z : T → Configuration X} {t : T} {p : X}

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Fact (B.Regular ⊤)] in
private lemma cfam_const {a : Connection X AdjointGaugeGroup}
    (ha : B.adjointGaugeBundle.SmoothConnection ⊤ a) :
    B.adjointGaugeBundle.ConnectionFamily ⊤ (fun _ : T => a) :=
  fun _ p => Bundle.SmoothConnectionWithin.connectionFamilyWithin (ha p)

omit [DimensionLEFour E] [CompactSpace X] in
private lemma default_fam :
    B.adjointGaugeBundle.ConnectionFamily ⊤ (fun _ : T => B.adjointGaugeBundle.defaultConn) :=
  cfam_const B (xSm_referenceConfig B).A

omit [CompactSpace X] [Fact (B.Regular ⊤)] in
private lemma center_mix (hA : B.adjointGaugeBundle.ConnectionFamily ⊤ A) :
    B.MixedConfig n m (fun s => Configuration.pair (A s) 0) t p :=
  Bundle.ConfigFamilyAt.mixedConfig ⟨hA t p, Bundle.smoothSectionAt_zero⟩

omit [CompactSpace X] in
/-- Mixed fields have C¹ regularity on slices locally. -/
private lemma eventually_VA (h : B.configDifferences.MixedSection n m z t p) :
    ∀ᶠ w : T × X in 𝓝 (t, p), B.configDifferences.SmoothSectionAt 1 (z w.1) w.2 := by
  filter_upwards [h.eventually ((config_good B).of_le le_top p)] with w hw
  exact hw.right (r := 1) ((show 1 + 3 ≤ 16 by decide).trans (high_order m))

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Fact (B.Regular ⊤)] in
private lemma theta_fam (hq : Equation.RegularFamily B.rotationBundle q) :
    B.rotationBundle.SolderFamily ⊤ (fun s => (q s).solderForm) :=
  fun s p => hq.solder s p (mem_univ p)

omit [CompactSpace X] in
private lemma principal_mix (hq : Equation.RegularFamily B.rotationBundle q)
    (hA : B.adjointGaugeBundle.ConnectionFamily ⊤ A) (h : B.configDifferences.MixedSection n (m+1) z t p) :
    B.equationTarget.MixedSection n m (fun s => principalOp B (q s).solderForm (A s) (z s)) t p :=
  (isOpFamily_principal (bundle_good B) (theta_fam B hq) hA).mix
    (config_good B) (out_good B) (mem_univ t) h

omit [DimensionLEFour E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X]
    [CompactSpace X] in
private lemma zero_smooth (hq : Equation.RegularFamily B.rotationBundle q)
    (hA : B.adjointGaugeBundle.ConnectionFamily ⊤ A) :
    (B.configDifferences.pull Prod.snd).SmoothFiberMap (B.equationTarget.pull Prod.snd) ⊤
      (fun w : T × X => (q w.1).zero B (A w.1) w.2) :=
  fun w => Equation.RegularFamilyOn.no_zeroW hq uniqueDiffOnLeaves_univ
    (Bundle.regularOn_univ.mpr (bundle_good B))
    (fun s x _ => Bundle.ConnectionFamilyWithin.of_le (hA s x) le_top) w (mem_univ w.2)

omit [CompactSpace X] in
private lemma zero_mix (hq : Equation.RegularFamily B.rotationBundle q)
    (hA : B.adjointGaugeBundle.ConnectionFamily ⊤ A)
    (h : B.configDifferences.MixedSection n m z t p) :
    B.equationTarget.MixedSection n m (fun s x => (q s).zero B (A s) x (z s x)) t p :=
  h.postFam (h := fun s => (q s).zero B (A s)) ((zero_smooth B hq hA).of_le le_top (t, p))

include E in
omit [CompactSpace X] in
/-- Apply the fiber derivative of a smooth family of bundle maps. -/
private lemma deriv_mix {F G : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {P : VectorBundle X F} {Q : VectorBundle X G}
    (h : T → X → F → G)
    (hh : (P.pull Prod.snd).SmoothFiberMap (Q.pull Prod.snd) ⊤
      (fun w : T × X => h w.1 w.2))
    {f g : T → X → F} (hf : P.MixedSection n m f t p) (hg : P.MixedSection n m g t p) :
    Q.MixedSection n m (fun s x => fderiv ℝ (h s x) (f s x) (g s x)) t p :=
  Bundle.MixedSection.postFam (b := P.sum P) (c := Q)
    (h := fun s x y => fderiv ℝ (h s x) y.1 y.2) (hf.prodMk hg)
    (hh.fiberDeriv_apply le_top (t, p))

omit [CompactSpace X] in
private lemma zero_deriv_mix (hq : Equation.RegularFamily B.rotationBundle q)
    (hA : B.adjointGaugeBundle.ConnectionFamily ⊤ A)
    (hc : B.configDifferences.MixedSection n m c t p) (hz : B.configDifferences.MixedSection n m z t p) :
    B.equationTarget.MixedSection n m (fun s x => fderiv ℝ ((q s).zero B (A s) x) (c s x) (z s x)) t p :=
  deriv_mix m (fun s => (q s).zero B (A s)) (zero_smooth B hq hA) hc hz

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Fact (B.Regular ⊤)] in
private lemma c_slice (hA : B.adjointGaugeBundle.ConnectionFamily ⊤ A) (s : T) :
    B.adjointGaugeBundle.SmoothConnection ⊤ (A s) :=
  fun p => Bundle.ConnectionFamilyWithin.smoothConnectionWithin (hA s p)

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [CompactSpace X] in
/--
Expansion of the remainder `rest` at `(A,0)` in spite of the different origin
`referenceConfig` for coordinates. The only extra principal term acts on a smooth
section `d`, the displacement of `referenceConfig` from `(A,0)`.
-/
private lemma rest_apply {q : Equation X} {A : Connection X AdjointGaugeGroup}
    (hA : B.adjointGaugeBundle.SmoothConnection ⊤ A) {d z : Configuration X} (hd : B.configDifferences.SmoothSectionAt 1 d p) (hz : B.configDifferences.SmoothSectionAt 1 z p)
    (he : Configuration.pair A 0 + d = referenceConfig B) :
    lowerOrder B q A z p = principalOp B q.solderForm A d p + q.zero B A p ((d + z) p) := by
  have ha : B.configDifferences.SmoothSectionAt 1 (d + z) p := hd.add hz
  rw [lowerOrder, Pi.sub_apply, ← he, add_assoc, Equation.operator,
    Equation.operatorWithin_eq_principalWithin_add (mem_univ p) uniqueDiffOnLeaves_univ (bundle_good B p) ((hA p).of_le le_top) ha,
    principalWithin_add (mem_univ p) uniqueDiffOnLeaves_univ (bundle_good B p) hd hz,
    add_right_comm, add_sub_cancel_right]

omit [CompactSpace X] in
theorem mixedSection_rest (hq : Equation.RegularFamily B.rotationBundle q)
    (hA : B.adjointGaugeBundle.ConnectionFamily ⊤ A) (hz : B.configDifferences.MixedSection n m z t p) :
    B.equationTarget.MixedSection n m (fun s => lowerOrder B (q s) (A s) (z s)) t p := by
  let d (s : T) := referenceConfig B - Configuration.pair (A s) 0
  have hd : B.configDifferences.MixedSection n (m+1) d t p :=
    (center_mix B (m+1) (default_fam B)).sub (center_mix B (m+1) hA)
  have hdz : B.configDifferences.MixedSection n m (fun s => d s + z s) t p :=
    (hd.lower (Nat.le_succ m)).add hz
  refine Bundle.MixedSection.congr ((principal_mix B m hq hA hd).add (zero_mix B m hq hA hdz)) ?_
  filter_upwards [eventually_VA B (m+1) hd, eventually_VA B m hz] with w hd' hz'
  exact rest_apply B (c_slice B hA w.1) hd' hz' (add_sub_cancel _ _)

omit [CompactSpace X] in
/-- The full operator loses one derivative. -/
theorem mixedSection_op (hq : Equation.RegularFamily B.rotationBundle q)
    (hc : B.MixedConfig n (m+1) c t p) :
    B.equationTarget.MixedSection n m (fun s => (q s).operator B (c s)) t p := by
  have hz := xMixW_iff_vMixW.mp hc
  refine Bundle.MixedSection.congr ((principal_mix B m hq (default_fam B) hz).add
    (mixedSection_rest B m hq (default_fam B) (hz.lower (Nat.le_succ m)))) ?_
  refine Eventually.of_forall fun w => ?_
  simp only [lowerOrder, configDifference_eq, add_sub_cancel, Pi.sub_apply]

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [CompactSpace X] in
/-- Zeroth-order expansion of the derivative remainder. -/
private lemma lin_apply {q : Equation X} (hq : q.RegularBackground B.rotationBundle)
    {A : Connection X AdjointGaugeGroup}
    (hA : B.adjointGaugeBundle.SmoothConnection ⊤ A) {c d z : Configuration X} (hd : B.configDifferences.SmoothSectionAt 1 d p) (hz : B.configDifferences.SmoothSectionAt 1 z p)
    (he : Configuration.pair A 0 + d = c) :
    (q.linearization B c z - principalOp B q.solderForm A z) p = fderiv ℝ (q.zero B A p) (d p) (z p) := by
  rw [← he, Pi.sub_apply, Equation.linearization,
    Equation.linearizationWithin_eq_principalWithin_add (mem_univ p) uniqueDiffOnLeaves_univ (bundle_good B p) ((hA p).of_le le_top)
      hd hz (diff_rx B hq p), add_sub_cancel_left]

omit [CompactSpace X] in
theorem mixedSection_lin_sub_principal
    (hq : Equation.RegularFamily B.rotationBundle q)
    (hA : B.adjointGaugeBundle.ConnectionFamily ⊤ A)
    (hc : B.MixedConfig n m c t p) (hz : B.configDifferences.MixedSection n m z t p) :
    B.equationTarget.MixedSection n m
      (fun s => (q s).linearization B (c s) (z s) - principalOp B (q s).solderForm (A s) (z s)) t p := by
  let d (s : T) := c s - Configuration.pair (A s) 0
  have hd : B.configDifferences.MixedSection n m d t p := hc.sub (center_mix B m hA)
  refine Bundle.MixedSection.congr (zero_deriv_mix B m hq hA hd hz) ?_
  filter_upwards [eventually_VA B m hd, eventually_VA B m hz] with w hd' hz'
  exact lin_apply B (hq.apply w.1 (rot_good B)) (c_slice B hA w.1) hd' hz' (add_sub_cancel _ _)

end

open scoped ContDiff

/-! ## Mapping properties -/

-- Pass from the local mixed regularity criterion to the global statement, simultaneously
-- identifying the section values and proving smoothness as a map into YC.
private lemma Q_fam {q : T → Equation X} (hq : Equation.RegularFamily B.rotationBundle q)
    {x : T → ConfigurationSpace B (m+1)} (hx : Smooth ⊤ x) :
    Smooth ⊤ (fun t => monopoleMap B (q t) m (x t)) ∧
      ∀ t, (monopoleMap B (q t) m (x t)).val = (q t).operator B (configuration (x t)) := by
  simp only [Q_def]
  have h (t : T) := (Bundle.mixedSection_iff (out_good B)).mp
    (fun p => mixedSection_op B m hq (sa_iff_xMix.mp (hx t) p))
  exact ⟨fun t => (h t).2, fun t => Bundle.val_toSobolev (h t).1.self_of_nhds⟩

private lemma Rest_fam {q : T → Equation X} (hq : Equation.RegularFamily B.rotationBundle q)
    {A : T → Connection X AdjointGaugeGroup} (hA : B.adjointGaugeBundle.ConnectionFamily ⊤ A)
    {x : T → ConfigurationSpace B m} (hx : Smooth ⊤ x) :
    Smooth ⊤ (fun t => sobolevLowerOrder B (q t) (A t) m (x t)) ∧
      ∀ t, (sobolevLowerOrder B (q t) (A t) m (x t)).val = lowerOrder B (q t) (A t) (x t).val := by
  simp only [Rest_def]
  have h (t : T) := (Bundle.mixedSection_iff (out_good B)).mp
    (fun p => mixedSection_rest B m hq hA ((Bundle.smoothAt_iff_mixedSection (config_good B)).mp (hx t) p))
  exact ⟨fun t => (h t).2, fun t => Bundle.val_toSobolev (h t).1.self_of_nhds⟩

theorem smooth_Q {q : T → Equation X}
    (hq : Equation.RegularFamily B.rotationBundle q) :
    Smooth ⊤ (fun z : T × ConfigurationSpace B (m+1) => monopoleMap B (q z.1) m z.2) :=
  (Q_fam B m (hq.comp smooth_fst (rot_good B)) smooth_snd).1

theorem smooth_Rest {q : T → Equation X}
    {A : T → Connection X AdjointGaugeGroup}
    (hq : Equation.RegularFamily B.rotationBundle q) (hA : B.adjointGaugeBundle.ConnectionFamily ⊤ A) :
    Smooth ⊤ (fun z : T × ConfigurationSpace B m => sobolevLowerOrder B (q z.1) (A z.1) m z.2) :=
  (Rest_fam B m (hq.comp smooth_fst (rot_good B))
    (fun z p => Bundle.ConnectionFamilyWithin.comp (hA z.1 p) (smooth_fst z)) smooth_snd).1

variable {q : Equation X} {A : Connection X AdjointGaugeGroup}

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [CompactSpace X] in
private lemma eqfam_const (hq : q.RegularBackground B.rotationBundle) :
    Equation.RegularFamily B.rotationBundle (fun _ : T => q) :=
  hq.regularFamily_aux (rot_good B)

theorem Q_val (hq : q.RegularBackground B.rotationBundle) (x : ConfigurationSpace B (m+1)) :
    (monopoleMap B q m x).val = q.operator B (configuration x) :=
  (Q_fam B m (eqfam_const B hq) smooth_id).2 x

theorem contDiff_Q (hq : q.RegularBackground B.rotationBundle) :
    ContDiff ℝ ∞ (monopoleMap B q m) :=
  (Q_fam B m (eqfam_const B hq) smooth_id).1.contDiff

theorem Q_eq_zero_iff (hq : q.RegularBackground B.rotationBundle)
    (x : ConfigurationSpace B (m+1)) :
    monopoleMap B q m x = 0 ↔ q.operator B (configuration x) = 0 := by
  rw [← Q_val B m hq]
  exact HilbertSections.val_injective.eq_iff.symm

theorem Rest_val (hq : q.RegularBackground B.rotationBundle)
    (hA : B.adjointGaugeBundle.SmoothConnection ⊤ A) (x : ConfigurationSpace B m) :
    (sobolevLowerOrder B q A m x).val = lowerOrder B q A x.val :=
  (Rest_fam B m (eqfam_const B hq) (cfam_const B hA) smooth_id).2 x

theorem contDiff_Rest (hq : q.RegularBackground B.rotationBundle)
    (hA : B.adjointGaugeBundle.SmoothConnection ⊤ A) :
    ContDiff ℝ ∞ (sobolevLowerOrder B q A m) :=
  (Rest_fam B m (eqfam_const B hq) (cfam_const B hA) smooth_id).1.contDiff

/-! ## Compact remainder -/

private lemma Principal_val (hq : q.RegularBackground B.rotationBundle)
    (hA : B.adjointGaugeBundle.SmoothConnection ⊤ A)
    (x : ConfigurationSpace B (m+1)) :
    (Principal B q.solderForm A m x).val = principalOp B q.solderForm A x.val :=
  funext (Principal_apply (bundle_good B) (theta_solder B hq) hA x)

theorem Q_sub_Principal (hq : q.RegularBackground B.rotationBundle)
    (hA : B.adjointGaugeBundle.SmoothConnection ⊤ A)
    (x : ConfigurationSpace B (m+1)) :
    monopoleMap B q m x - Principal B q.solderForm A m x =
      B.equationTarget.lower (m+1) m (sobolevLowerOrder B q A (m+1) x) := by
  apply HilbertSections.val_injective
  rw [HilbertSections.val_sub, Q_val B m hq, Principal_val B m hq hA,
    Bundle.lower_val (out_good B) (Nat.le_succ m), Rest_val B (m+1) hq hA, lowerOrder, config_eq]

theorem compact_fderiv_Q_sub_Principal
    (hq : q.RegularBackground B.rotationBundle)
    (hA : B.adjointGaugeBundle.SmoothConnection ⊤ A) (x : ConfigurationSpace B (m+1)) :
    IsCompactOperator ⇑(fderiv ℝ (monopoleMap B q m) x - Principal B q.solderForm A m) :=
  compact_of_remainder
    ((contDiff_Q B m hq).differentiable (by simp) x)
    ((contDiff_Rest B (m+1) hq hA).differentiable (by simp) x)
    (Bundle.compact_lower (out_good B) (Nat.lt_succ_self m))
    (Q_sub_Principal B m hq hA)

/-! ## Linearization -/

private lemma x_val_smoothSection (x : ConfigurationSpace B m) :
    B.configDifferences.SmoothSection 1 x.val :=
  x.property.smoothSection (config_good B) (by
    exact_mod_cast (show 1 + 4 ≤ m from le_trans (by decide) (high_order m)))

theorem fderiv_Q_val (hq : q.RegularBackground B.rotationBundle) (x y : ConfigurationSpace B (m+1)) :
    (fderiv ℝ (monopoleMap B q m) x y).val = q.linearization B (configuration x) y.val := by
  -- Identify both sides at p by computing the derivative along x + t y.
  refine fderiv_val ((contDiff_Q B m hq).differentiable (by simp) x) fun p => ?_
  simp only [Q_val B m hq, config_add, HilbertSections.val_smul]
  exact Equation.hasDerivAt_operatorWithin (Set.mem_univ p) uniqueDiffOnLeaves_univ (bundle_good B p)
    (Bundle.SmoothConfigWithin.of_le (xSm_cfg x p) (by decide))
    (x_val_smoothSection B (m+1) y p) (diff_rx B hq p _)

theorem fderiv_Q_eq_Principal
    (hq : q.RegularBackground B.rotationBundle) (hA : B.adjointGaugeBundle.SmoothConnection ⊤ A)
    (hα : q.rotationConnection = q.solderForm.leviCivita B.rotationBundle) (hr : ∀ p, fderiv ℝ (q.prescription p) 0 = 0)
    (x : ConfigurationSpace B (m+1)) (hx : configuration x = Configuration.pair A 0) :
    fderiv ℝ (monopoleMap B q m) x = Principal B q.solderForm A m := by
  apply ContinuousLinearMap.ext; intro y
  apply HilbertSections.val_injective
  rw [fderiv_Q_val B m hq, Principal_val B m hq hA, hx]
  funext p
  simp only [Equation.linearization, Equation.linearizationWithin, Equation.diracWithin, Equation.conn, Configuration.pair_A, Configuration.pair_v,
    Pi.zero_apply, hr, zero_apply, sub_zero, Spinor.diracTerm,
    map_zero, ContinuousLinearMap.zero_comp, add_zero, hα]
  rfl

/-! ## Equivariance -/

theorem Q_act (hq : q.RegularBackground B.rotationBundle)
    (g : SobolevGaugeGroup B (m+2)) (x : ConfigurationSpace B (m+1)) :
    monopoleMap B q m ((configurationAction B (m+1)).act g x) = (outputRepresentation B m).lin g (monopoleMap B q m x) := by
  apply HilbertSections.val_injective
  rw [outputRepresentation_lin, Q_val B m hq, Q_val B m hq, config_configurationAction_act]
  have hB : B.Regular 2 := (bundle_good B).of_le le_top
  exact Equation.operator_act hq hB hB
    (g.hSm (k := 2) (le_trans (by decide) (high_order _))) rfl g.rot
    (fun p => Bundle.SmoothConfigWithin.of_le (xSm_cfg x p) (by decide))

end Yamabe.Gauge

end
end OAI
