module

public import OAI.Yamabe.Monopole.ConfigurationBundles
public import OAI.Yamabe.Localization.RegularOrbitTube
import OAI.Yamabe.Localization.OrbitLift
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Manifolds.BundleLinearEquiv
import OAI.Yamabe.Manifolds.Lie.Basic
public import OAI.Yamabe.Localization.InitialRigidityStatement
import OAI.Yamabe.Monopole.KineticEnergy
import OAI.Yamabe.Manifolds.Space.Local
public import OAI.Yamabe.Localization.NormalErrorBound

namespace OAI

/-!
# Working in frames

* Smoothness of a vertical isomorphism matching smooth regular spinors.
* Infinitesimal projection to normal spinor variations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section
namespace Yamabe.Localization.InitialSolution.Exact

open Topology Filter
open Manifolds Monopole
open SpinGaugeGroup (pos rot)
open scoped ContDiff NormedInstances

variable {X : Type} [TopologicalSpace X] [Space X]
    {x : X} {B C : Bundle X SpinGaugeGroup} {v w : X → Spinor}

private lemma sa_omega {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (h : ContDiffAt ℝ ω f x) :
    SmoothAt ⊤ f x := by
  apply SmoothAt.of_eventually_contDiffAt
  exact (h.eventually (by simp)).mono fun _ hy => hy.of_le le_top

private lemma framed (hv : B.positiveSpinors.SmoothSection ⊤ v) (x : X) :
    SmoothAt ⊤ (fun y => pos (B.frame x y)⁻¹ (v y)) x := by
  simp only [map_inv]
  exact hv x

/-! ## Lifting -/

private lemma regularSpinor_lift {a : Spinor} (h : RegularSpinor a) :
    ∃ f : Spinor × Spinor → SpinGaugeGroup, SmoothAt ⊤ f (a, a) ∧
      ∀ᶠ q in 𝓝 (a, a), ∀ g, rot g = 1 → pos g q.1 = q.2 → g = f q := by
  have hc : Continuous (fun p : GaugeGroup × Spinor => Spinor.gauge p.1 p.2) :=
    ((Spinor.gauge.smooth.comp smooth_fst).cle_apply smooth_snd).continuous
  have hf : ∀ g, Spinor.gauge g a = a → g = 1 := by
    intro g hg
    apply SpinGaugeGroup.gauge_injective
    rw [map_one]
    exact h.free (SpinGaugeGroup.rot_gauge _) ((SpinGaugeGroup.pos_gauge g).symm ▸ hg)
  obtain ⟨ψ, hs, he⟩ := lift_action (fun g v => Spinor.gauge g v) hc
    (Lie.exp GaugeGroup) (Lie.log GaugeGroup) (Lie.tendsto_log GaugeGroup) (Lie.exp_log_ee GaugeGroup)
    Spinor.act (fun ξ v => DFunLike.congr_fun (Spinor.gauge_exp ξ) v)
    a hf h.injective_act
  refine ⟨_, SpinGaugeGroup.gauge.smooth.comp_smoothAt ((Lie.smooth_exp GaugeGroup).comp_smoothAt (sa_omega hs)), ?_⟩
  filter_upwards [he] with q hq
  intro g rg eg
  rw [← SpinGaugeGroup.gauge_vert_of_rot_eq_one rg, SpinGaugeGroup.pos_gauge] at eg
  exact (SpinGaugeGroup.gauge_vert_of_rot_eq_one rg).symm.trans (congrArg SpinGaugeGroup.gauge (hq _ eg))

private lemma sa_match {g : X → SpinGaugeGroup}
    (hv : SmoothAt ⊤ v x) (hw : SmoothAt ⊤ w x) (h : RegularSpinor (v x))
    (rg : ∀ y, rot (g y) = 1)
    (e : ∀ y, pos (g y) (v y) = w y) :
    SmoothAt ⊤ g x := by
  obtain ⟨f, hf, he⟩ := regularSpinor_lift h
  let p y := (v y, pos (g x)⁻¹ (w y))
  have hp : SmoothAt ⊤ p x := hv.prodMk (smoothAt_const.cle_apply hw)
  have px : p x = (v x, v x) := by
    simp only [p, ← e, ← pos_mul, inv_mul_cancel, pos_one]
  rw [← px] at hf he
  have hs : SmoothAt ⊤ (fun y => g x * f (p y)) x := smoothAt_const.gmul (hf.comp hp)
  apply hs.congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.eventually he] with y hy
  rw [← inv_mul_eq_iff_eq_mul]
  apply hy
  · simp [rg]
  · rw [pos_mul, e]

/-- A vertical isomorphism of point-sets matching two regular spinors
is a smooth gauge isomorphism. In frames e.g. at x, prescribe its
value at x and recover it smoothly near x. -/
lemma gauge_match {g : X → SpinGaugeGroup} (r : B.rotationBundle = C.rotationBundle)
    (hv : B.positiveSpinors.SmoothSection ⊤ v) (hw : C.positiveSpinors.SmoothSection ⊤ w) (h : ∀ x, RegularSpinor (v x))
    (rg : ∀ y, rot (g y) = 1)
    (e : ∀ y, pos (g y) (v y) = w y) :
    B.Gauge C ⊤ g := by
  refine ⟨fun x => ?_, rg⟩
  apply sa_match (framed hv x) (framed hw x) ((h x).rotate _)
  · intro y
    have k : rot (B.frame x y) = rot (C.frame x y) := congrArg (·.frame x y) r
    rw [map_mul, map_mul, map_inv, k, rg, mul_one, inv_mul_cancel]
  · intro y
    rw [← pos_mul, mul_inv_cancel_right, pos_mul, e]

/-! ## NormalToGaugeOrbit projection -/

private noncomputable def fit (p : Spinor × Spinor) : GaugeAlgebra :=
  pinv (Spinor.act.flip p.1) p.2

private lemma sa_fit {a w : Spinor} (ha : RegularSpinor a) :
    SmoothAt ⊤ fit (a, w) :=
  sa_omega <|
    ((contDiffAt_pinv ha.injective_act).comp (f := fun p => Spinor.act.flip p.1) (a,w)
      (Spinor.act.flip.contDiff.comp contDiff_fst).contDiffAt).clm_apply contDiffAt_snd

private lemma fit_rotate (k : SpinGaugeGroup) {a w : Spinor} (ha : RegularSpinor a) :
    fit (pos k a, pos k w) = SpinGaugeGroup.adGauge k (fit (a, w)) :=
  pinv_frame ha.injective_act (SpinGaugeGroup.adGauge k) (pos k) (SpinGaugeGroup.inner_pos k)
    (fun ξ => SpinGaugeGroup.act_pos k ξ a) w

lemma exists_normal
    (hv : B.positiveSpinors.SmoothSection ⊤ v) (hw : B.positiveSpinors.SmoothSection ⊤ w) (h : ∀ x, RegularSpinor (v x)) :
    ∃ ξ, B.gaugeAlgebraBundle.SmoothSection ⊤ ξ ∧ ∀ x, NormalToGaugeOrbit (v x) (w x - Spinor.act (ξ x) (v x)) := by
  refine ⟨fun x => fit (v x, w x), ?_, fun x η => inner_pinv (h x).injective_act (w x) η⟩
  intro x
  have hs : SmoothAt ⊤ (fun y =>
      fit (pos (B.frame x y)⁻¹ (v y), pos (B.frame x y)⁻¹ (w y))) x :=
    (sa_fit ((h x).rotate _)).comp_of_eq (x := x)
      ((framed hv x).prodMk (framed hw x)) rfl
  simp only [fit_rotate _ (h _)] at hs
  simp only [map_inv] at hs
  exact hs

end Yamabe.Localization.InitialSolution.Exact

end
end OAI

namespace OAI

/-!
# Parallel spinors

A regular parallel spinor determines the connection. Thus, using
gauge invariance of `kin`, we obtain full uniqueness up to unique
gauge isomorphism.

We record also the exact quadratic scaling of `kin` for varying a
connection away from a parallel configuration.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section
namespace Yamabe.Localization.InitialSolution.Exact
open Manifolds Monopole
open scoped NormedInstances

venues X E
variable
  {q : Equation X} {B C : Bundle X SpinGaugeGroup} {z z' : Configuration X}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma frame_inv (hq : q.RegularBackground B.rotationBundle) (x : X) : (q.solderForm x).IsInvertible :=
  (hq.solder x (Set.mem_univ x)).2.self_of_nhdsWithin (Set.mem_insert ..)

private lemma nabla_shift_aux
    (s : Lie SO4) (a b : GaugeAlgebra) (w : Spinor) :
    SpinGaugeGroup.pos.dLie (s, a + b) w =
      SpinGaugeGroup.pos.dLie (s, a) w + Spinor.act b w := by
  have e : (s, a + b) = (s, a) + (0, b) :=
    Prod.ext (add_zero s).symm rfl
  rw [e, map_add, SpinGaugeGroup.dLie_pos_gauge]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private lemma nabla_shift
    (par : q.nabla B z.A z.v = 0) (a : X → E →L[ℝ] GaugeAlgebra) (x : X) (u : E) :
    q.nabla B (z.A + a) z.v x u = Spinor.act (a x u) (z.v x) := by
  let d := diff (fun y => (B.positiveSpinors.frame x y).symm (z.v y)) x u
  have h : d + SpinGaugeGroup.pos.dLie (q.rotationConnection x u, z.A x u) (z.v x) = 0 :=
    DFunLike.congr_fun (congrFun par x) u
  change d + SpinGaugeGroup.pos.dLie (q.rotationConnection x u, z.A x u + a x u) (z.v x) = _
  rw [nabla_shift_aux, ← add_assoc, h, zero_add]

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma parallel_ext
    (par : q.nabla B z.A z.v = 0)
    (par' : q.nabla B z'.A z'.v = 0)
    (h : ∀ x, RegularSpinor (z.v x)) (e : z.v = z'.v) :
    z = z' := by
  refine Configuration.ext ?_ e
  funext x
  apply ContinuousLinearMap.ext
  intro u
  symm
  apply sub_eq_zero.mp
  apply (h x).act_ne
  show Spinor.act ((z'.A - z.A) x u) _ = 0
  rw [← nabla_shift par, add_sub_cancel, e, par']
  rfl

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
private lemma transport {g : X → SpinGaugeGroup}
    (hB : B.Regular ⊤) (hC : C.Regular ⊤) (r : B.rotationBundle = C.rotationBundle)
    (hq : q.RegularBackground B.rotationBundle) (hz : B.SmoothConfig ⊤ z) (hg : B.Gauge C ⊤ g)
    (par : q.nabla B z.A z.v = 0) :
    q.nabla C (B.act C g z).A (B.act C g z).v = 0 := by
  have hz' : B.SmoothConfig 1 z := fun x =>
    ⟨SmoothWithin.of_le (hz x).1 le_top, SmoothWithin.of_le (hz x).2 le_top⟩
  have hg' : B.Gauge C 2 g := ⟨fun x => SmoothWithin.of_le (hg.1 x) le_top, hg.2⟩
  funext x
  rw [Pi.zero_apply, ← Equation.kineticDensity_eq_zero (frame_inv hq x),
      Equation.kineticDensity_act_gauge hB hC r hq hz' hg', Equation.kineticDensity_eq_zero (frame_inv hq x), par]
  rfl

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem rigidity : Rigidity X := by
  intro a q B C z z' hB hC r hq hz hz' par par' hv hv'
  choose g rg eg using fun x => exists_match (hv x) (hv' x)
  have hg := gauge_match r hz.v hz'.v (fun x => regularSpinor (hv x)) rg eg
  have w := transport hB hC r hq hz hg par
  refine ⟨g, ⟨hg, ?_⟩, ?_⟩
  · exact (parallel_ext par' w (fun x => regularSpinor (hv' x)) (funext eg).symm).symm
  · rintro u ⟨hu, e⟩
    subst z'
    funext x
    exact (regularSpinor (hv x)).injects ((hu.2 x).trans (rg x).symm) (eg x).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma parallel_scale (par : q.nabla B z.A z.v = 0)
    {dz : Configuration X} (hw : dz.v = 0) (t : ℝ) (x : X) :
    q.kineticDensity B (z + t • dz) x = t ^ 2 * q.kineticDensity B (z + dz) x := by
  unfold Equation.kineticDensity Equation.kinW
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Configuration.add_A, Configuration.add_v, Configuration.smul_A, Configuration.smul_v, hw, smul_zero, add_zero]
  rw [nabla_shift par (t • dz.A), nabla_shift par dz.A, Pi.smul_apply,
    smul_apply, map_smul, smul_apply,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

end Yamabe.Localization.InitialSolution.Exact

end
end OAI

namespace OAI

/-!
# Vanishing argument

Assumes a *normal* variation and analytical inputs along the line:
smooth configurations and a continuously differentiable residual,
with no first-order term by hypothesis.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section

namespace Yamabe.Localization.InitialSolution.Exact
open MeasureTheory Topology Filter
open Manifolds Monopole
open scoped NormedInstances

venues X E
variable [CompactSpace X] [Boundaryless X] [Nonempty X]
  {q : Equation X} {B : Bundle X SpinGaugeGroup} {z dz : Configuration X}
  {a : X → TwistedAlmostKahler E} {k : Calibration.Coefficients} {t H L : ℝ}
  [IsFiniteMeasure q.metric.volumeMeasure] [q.metric.volumeMeasure.IsOpenPosMeasure]

theorem vanish
    (cal : Calibrated a k t H L q B)
    (sol : q.operator B z = 0)
    (par : q.nabla B z.A z.v = 0)
    (reg : ∀ x, (a x).distRegularOrbit (q.solderForm x) (z.v x) = 0)
    (line : ∀ s : ℝ, B.SmoothConfig ⊤ (z + s • dz))
    (lin : q.linearization B z dz = 0)
    (normal : ∀ x, NormalToGaugeOrbit (z.v x) (dz.v x))
    (hw : Continuous (fun x => ‖dz.v x‖))
    (hd : ∀ s x, HasDerivAt (fun r : ℝ => q.operator B (z + r • dz) x)
      (q.linearization B (z + s • dz) dz x) s)
    (hc : Continuous (fun p : ℝ × X => ‖q.linearization B (z + p.1 • dz) dz p.2‖)) :
    dz = 0 := by
  obtain ⟨c, cp, C, Cp, r, rp, fund⟩ := cal.integralBound
  have small : ∀ᶠ s : ℝ in 𝓝 0, ∀ x ∈ (Set.univ : Set X), ‖s • dz.v x‖ < r := by
    simp only [norm_smul]
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    have h : Continuous (fun p : ℝ × X => ‖p.1‖ * ‖dz.v p.2‖) :=
      continuous_fst.norm.mul (hw.comp continuous_snd)
    exact h.continuousAt.eventually (gt_mem_nhds (by simpa))
  have aux (A : X → ℝ) (ha : Continuous A) (hn : ∀ x, 0 ≤ A x)
      (le : ∀ (s : ℝ) x, s ^ 2 * A x ≤ q.kineticDensity B (z + s • dz) x + ‖s • dz.v x‖ ^ 2) :
      ∀ x, A x = 0 := by
    refine force q.metric.volumeMeasure
      (fun s => q.operator B (z + s • dz)) (fun s => q.linearization B (z + s • dz) dz)
      (by simpa) (by simpa) hd hc cp Cp A ha hn ?_
    filter_upwards [small] with s hs
    apply (fund z.v (fun x => s • dz.v x) reg (fun x => (normal x).smul s)
      (fun x => hs x (Set.mem_univ x)) (line s) (fun _ => rfl)).mono
    exact fun x => sub_le_sub_right (mul_le_mul_of_nonneg_left (le s x) cp.le) _
  -- The normal spinor variation vanishes
  have spin : dz.v = 0 := by
    have le (s : ℝ) (x) :
        s ^ 2 * ‖dz.v x‖ ^ 2 ≤ q.kineticDensity B (z + s • dz) x + ‖s • dz.v x‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      exact le_add_of_nonneg_left (q.kineticDensity_nonneg ..)
    funext x
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      (aux _ (hw.pow 2) (fun _ => sq_nonneg _) le x))
  -- Parallel at parameter 1, so equality by parallel uniqueness
  have sm : B.SmoothConfig ⊤ (z + dz) := by simpa using line 1
  have ck : Continuous (q.kineticDensity B (z + dz)) :=
    Equation.continuous_kineticDensity cal.bundle cal.equation fun x =>
      ⟨SmoothWithin.of_le (sm x).1 le_top, SmoothWithin.of_le (sm x).2 le_top⟩
  have par' : q.nabla B (z + dz).A (z + dz).v = 0 := by
    funext x
    apply (Equation.kineticDensity_eq_zero (frame_inv cal.equation x)).mp
    refine aux _ ck (q.kineticDensity_nonneg _ _) ?_ x
    intro s y
    rw [parallel_scale par spin]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have e := parallel_ext par par' (fun x => regularSpinor (reg x)) (by simp [spin])
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

end Yamabe.Localization.InitialSolution.Exact

end

end OAI
