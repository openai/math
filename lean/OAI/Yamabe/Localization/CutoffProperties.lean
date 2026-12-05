module

public import OAI.Yamabe.Localization.GeometricBounds
import OAI.Yamabe.Monopole.AlmostKahlerValid
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.ChartCalculus

namespace OAI

/-! Basic validity and cutoff properties. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace Yamabe.Localization.HybridGeometry
open Yamabe Manifolds Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venues X E
variable {P Q : Type} [TopologicalSpace P] [Space P] [TopologicalSpace Q] [Space Q]
variable {b : HybridGeometry X} {o : Orientation X} {x : X} {c : P → HybridGeometry X} {p : P}
    {B C : ℝ}

-- Families

section

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ E] [RegularModel X ⊤]

public theorem RegularAt.const (h : b.RegularAt o x) (p : P) :
    RegularFamilyAt o (fun _ => b) p x := by
  have hs : SmoothAt ⊤ Prod.snd (p, x) := smoothAt_snd
  exact {
    g := h.g.comp (f := Prod.snd) (y := (p, x)) hs (mapsTo_univ _ _)
    σ := h.σ.comp_of_eq hs rfl
    almostKahler := fun hx => (h.almostKahler hx).const p
  }

public theorem Regular.const (h : b.Regular o) :
    RegularFamily o (fun _ : P => b) :=
  fun p x => (h x).const p

public theorem RegularFamilyAt.reparam {f : Q → P} {q : Q}
    (h : RegularFamilyAt o c (f q) x) (hf : SmoothAt ⊤ f q) :
    RegularFamilyAt o (c ∘ f) q x := by
  let r := fun z : Q × X => (f z.1, z.2)
  have hs : SmoothAt ⊤ r (q, x) :=
    (hf.comp_of_eq smoothAt_fst rfl).prodMk smoothAt_snd
  exact {
    g := h.g.comp (f := r) (y := (q, x)) hs (mapsTo_univ _ _)
    σ := h.σ.comp_of_eq hs rfl
    almostKahler := fun hx => (h.almostKahler hx).comp hf
  }

public theorem RegularFamily.reparam {f : Q → P}
    (h : RegularFamily o c) (hf : Smooth ⊤ f) :
    RegularFamily o (c ∘ f) :=
  fun q x => (h (f q) x).reparam (hf q)

public theorem RegularFamilyAt.goodAt (h : RegularFamilyAt o c p x) :
    (c p).RegularAt o x := by
  have hs : SmoothAt ⊤ (Prod.mk p) x := smoothAt_const.prodMk smoothAt_id
  exact {
    g := h.g.comp (f := Prod.mk p) (y := x) hs (mapsTo_univ _ _)
    σ := h.σ.comp_of_eq hs rfl
    almostKahler := fun hx => (h.almostKahler hx).slice
  }

public theorem RegularFamily.good (h : RegularFamily o c) (p : P) :
    (c p).Regular o :=
  fun x => (h p x).goodAt

end

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ E] in
public theorem RegularFamilyAt.congr_of_eventuallyEq
    (h : RegularFamilyAt o c p x) {d : P → HybridGeometry X} (hcd : d =ᶠ[𝓝 p] c) :
    RegularFamilyAt o d p x := by
  have he : ∀ᶠ z : P × X in 𝓝 (p, x), d z.1 = c z.1 :=
    hcd.comp_tendsto (continuous_fst.continuousAt (x := (p, x)))
  have hg : ∀ᶠ z : P × X in 𝓝 (p, x), (d z.1).g z.2 = (c z.1).g z.2 :=
    he.mono fun z hz => congrArg (·.g z.2) hz
  exact {
    g := h.g.congr_of_eventuallyEq_insert (hg.filter_mono nhdsWithin_le_nhds)
    σ := h.σ.congr_of_eventuallyEq (he.mono fun z hz => congrArg (·.σ z.2) hz)
    almostKahler := fun hx =>
      (h.almostKahler (hcd.eq_of_nhds ▸ hx)).congr .rfl hg
        (he.mono fun z hz => congrArg (·.kahlerData z.2) hz)
  }

-- Bounds

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
public theorem BoundAt.mono (h : b.BoundAt B C x)
    (hB : 0 < B) (hC : 0 < C) {B' C' : ℝ} (hB' : B ≤ B') (hC' : C ≤ C') :
    b.BoundAt B' C' x := by
  refine ⟨h.σ, fun v => (h.dσ v).trans ?_, ?_, fun hx => (h.almostKahler hx).mono hB hB' hC'⟩
  · have hpos : 0 < C ^ 2 := sq_pos_of_pos hC
    have : 0 ≤ b.g x v v :=
      nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h.dσ v)) hpos
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC.le hC' _) this
  · exact fun hx => (neg_le_neg hC').trans (h.scalar hx)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
public theorem Bound.mono (h : b.Bound B C)
    (hB : 0 < B) (hC : 0 < C) {B' C' : ℝ} (hB' : B ≤ B') (hC' : C ≤ C') :
    b.Bound B' C' :=
  fun x => (h x).mono hB hC hB' hC'

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
public theorem good_ordinary {g : Riemannian X} (o : Orientation X) (hg : g.SmoothMetric ⊤) :
    (ordinary g).Regular o :=
  fun x => ⟨hg x, smoothAt_const, fun hx => (lt_irrefl (0 : ℝ) hx).elim⟩

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
public theorem bound_ordinary {g : Riemannian X} (B : ℝ) (hg : g.SmoothMetric ⊤)
    (h : ∀ x, -C ≤ g.scalar x) : (ordinary g).Bound B C := by
  intro x
  refine ⟨left_mem_Icc.mpr zero_le_one, ?_, fun _ => h x,
    fun hx => (lt_irrefl (0 : ℝ) hx).elim⟩
  intro v
  simpa [ordinary, diff_const] using mul_nonneg (sq_nonneg C) ((hg x).isGram.nonneg v)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
public theorem bound_pure {g : Riemannian X} (hg : g.SmoothMetric ⊤) {ak : X → TwistedAlmostKahler E}
    (h : ∀ x, TwistedAlmostKahler.Bound B C (g x) (ak x)) :
    (HybridGeometry.pure g ak).Bound B C := by
  intro x
  refine ⟨right_mem_Icc.mpr zero_le_one, ?_, fun hx => (lt_irrefl (1 : ℝ) hx).elim,
    fun _ => h x⟩
  intro v
  simpa [HybridGeometry.pure, diff_const] using mul_nonneg (sq_nonneg C) ((hg x).isGram.nonneg v)

-- The cutoff. The square ensures |d(cutoff)|² ≤ const * cutoff.

public theorem one_le_cutoffBound : 1 ≤ cutoffBound := by
  unfold cutoffBound
  exact le_add_of_nonneg_right (by positivity)

open Real (smoothTransition)

private lemma smooth_curve (a : ℝ) : Smooth ⊤ (fun s => smoothStep (s - a)) :=
  Smooth.of_contDiff <|
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).pow _

private lemma hinge_le_one (s : ℝ) : smoothStep s ≤ 1 :=
  pow_le_one₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

private lemma hinge_zero {s a : ℝ} (h : s ≤ a) : smoothStep (s - a) = 0 := by
  unfold smoothStep
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

private lemma hinge_one {s a : ℝ} (h : a + 0.2 ≤ s) : smoothStep (s - a) = 1 := by
  unfold smoothStep
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_pow]

private lemma slope_bound {s : ℝ} (hs : s ∈ Icc (-5 : ℝ) 5) :
    (10 * deriv smoothTransition s)^2 ≤ cutoffBound^2 := by
  let f := fun s => ‖deriv smoothTransition s‖
  have hc : Continuous f :=
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).norm
  have hb : BddAbove (f '' Icc (-5) 5) := (isCompact_Icc.image hc).bddAbove
  have h : f s ≤ sSup (f '' Icc (-5) 5) := le_csSup hb (mem_image_of_mem f hs)
  apply sq_le_sq.mpr
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 10)]
  apply le_trans _ (le_abs_self cutoffBound)
  unfold cutoffBound
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  exact mul_le_mul_of_nonneg_left (h.trans (le_abs_self _)) (by norm_num)

private lemma curve_deriv (a s v : ℝ) :
    diff (fun s => smoothStep (s - a)) s v =
    10 * deriv smoothTransition (5 * (s - a)) *
      smoothTransition (5 * (s - a)) * v := by
  have hd :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  have hs := (((hd _).hasDerivAt.comp s
    (((hasDerivAt_id' s).sub_const a).const_mul 5)).fun_pow 2)
  simp only [Function.comp_def] at hs
  unfold smoothStep
  rw [diff_selfModel, hs.hasFDerivAt.fderiv]
  simp
  ring

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
private lemma hinge_estimate (h : b.BoundAt B C x) (hg : b.RegularAt o x)
    (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (v : E) :
    diff ((fun s => smoothStep (s - a)) ∘ b.σ) x v ^ 2 ≤
      (cutoffBound * C) ^ 2 * b.g x v v * smoothStep (b.σ x - a) := by
  rw [diff_comp (((smooth_curve a) _).of_le le_top) (hg.σ.of_le le_top),
      ContinuousLinearMap.comp_apply, curve_deriv, mul_pow, mul_pow]
  let s := 5 * (b.σ x - a)
  have hs : s ∈ Icc (-5 : ℝ) 5 := by
    constructor <;> unfold s <;> linarith [h.σ.1, h.σ.2, ha.1, ha.2]
  calc
    _ ≤ cutoffBound ^ 2 * smoothTransition s ^ 2 * (C ^ 2 * b.g x v v) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right (slope_bound hs) (sq_nonneg _)) (h.dσ v)
        (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by
      change _ = _ * smoothTransition s ^ 2
      rw [mul_pow cutoffBound]
      ring

section

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤]

public theorem energyCutoff_nonneg (b : HybridGeometry X) (x : X) : 0 ≤ b.energyCutoff x :=
  sq_nonneg _

public theorem energyCutoff_le_one (b : HybridGeometry X) (x : X) : b.energyCutoff x ≤ 1 :=
  hinge_le_one _

public theorem energyCutoff_zero (h : b.σ x ≤ 0.6) : b.energyCutoff x = 0 :=
  hinge_zero h

public theorem energyCutoff_one (h : 0.8 ≤ b.σ x) : b.energyCutoff x = 1 :=
  hinge_one ((by norm_num : _ ≤ _).trans h)

public theorem RegularAt.energyCutoff (h : b.RegularAt o x) : SmoothAt ⊤ b.energyCutoff x :=
  (smooth_curve 0.6).comp_smoothAt h.σ

public theorem Regular.energyCutoff (h : b.Regular o) : Smooth ⊤ b.energyCutoff :=
  (smooth_curve 0.6).comp h.σ

public theorem RegularFamily.energyCutoff (h : RegularFamily o c) :
    Smooth ⊤ (fun z : P × X => (c z.1).energyCutoff z.2) :=
  (smooth_curve 0.6).comp h.σ

end

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
public theorem BoundAt.energyCutoffDerivative (h : b.BoundAt B C x) (hg : b.RegularAt o x) (v : E) :
    diff b.energyCutoff x v ^ 2 ≤ (cutoffBound * C) ^ 2 * b.g x v v * b.energyCutoff x :=
  hinge_estimate h hg 0.6 ⟨by norm_num, by norm_num⟩ v

section

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤]

public theorem equationCutoff_nonneg (b : HybridGeometry X) (x : X) : 0 ≤ b.equationCutoff x :=
  sq_nonneg _

public theorem equationCutoff_le_one (b : HybridGeometry X) (x : X) : b.equationCutoff x ≤ 1 :=
  hinge_le_one _

public theorem equationCutoff_zero (h : b.σ x ≤ 0.2) : b.equationCutoff x = 0 :=
  hinge_zero h

public theorem equationCutoff_one (h : 0.4 ≤ b.σ x) : b.equationCutoff x = 1 :=
  hinge_one ((by norm_num : _ ≤ _).trans h)

public theorem RegularAt.equationCutoff (h : b.RegularAt o x) : SmoothAt ⊤ b.equationCutoff x :=
  (smooth_curve 0.2).comp_smoothAt h.σ

public theorem Regular.equationCutoff (h : b.Regular o) : Smooth ⊤ b.equationCutoff :=
  (smooth_curve 0.2).comp h.σ

public theorem RegularFamily.equationCutoff (h : RegularFamily o c) :
    Smooth ⊤ (fun z : P × X => (c z.1).equationCutoff z.2) :=
  (smooth_curve 0.2).comp h.σ

end

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
public theorem BoundAt.equationCutoffDerivative (h : b.BoundAt B C x) (hg : b.RegularAt o x) (v : E) :
    diff b.equationCutoff x v ^ 2 ≤ (cutoffBound * C) ^ 2 * b.g x v v * b.equationCutoff x :=
  hinge_estimate h hg 0.2 ⟨by norm_num, by norm_num⟩ v

end Yamabe.Localization.HybridGeometry

end
end OAI

namespace OAI

/-! Basic validity and cutoff properties. -/

set_option autoImplicit false
public section
open Set Filter Topology

namespace Yamabe.Localization.HybridGeometry
open Yamabe Manifolds Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venues X E
variable {P Q : Type} [TopologicalSpace P] [Space P] [TopologicalSpace Q] [Space Q]
variable {b : HybridGeometry X} {o : Orientation X} {x : X} {c : P → HybridGeometry X} {p : P}
    {B C : ℝ}

-- Families

section

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ E] [RegularModel X ⊤]

end

-- Bounds

-- Constructors

-- Energy cutoff

section

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤]

end

-- Equation cutoff

section

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤]

end

end Yamabe.Localization.HybridGeometry

end

end OAI
