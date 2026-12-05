module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.Yamabe.Surgery.ToricCorner.FormsBasic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace OAI

/-!
Elementary calculus of two-jets for computing Hessians. A smooth convex
regularization used in the corner center. Ideal toric data from a strictly convex
potential.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
open Filter Topology

namespace Yamabe.Surgery.ToricCorner.Center

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bundle smoothness and explicit expressions for the first two derivatives. -/
structure Jet (f : E → ℝ) (p : E) (df : E → ℝ) (ddf : E → E → ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ f p
  fst (v : E) : fderiv ℝ f p v = df v
  snd (v w : E) : fderiv ℝ (fderiv ℝ f) p v w = ddf v w

namespace Jet
variable {f g : E → ℝ} {p : E} {df dg : E → ℝ} {ddf ddg : E → E → ℝ}

lemma actual (hf : ContDiffAt ℝ ∞ f p) :
    Jet f p (fderiv ℝ f p) (fun v => fderiv ℝ (fderiv ℝ f) p v) :=
  ⟨hf, fun _ => rfl, fun _ _ => rfl⟩

lemma const (c : ℝ) : Jet (fun _ => c) p (fun _ => 0) (fun _ _ => 0) :=
  ⟨contDiffAt_const, by simp, by simp⟩

lemma linear (L : E →L[ℝ] ℝ) : Jet L p L (fun _ _ => 0) :=
  ⟨L.contDiff.contDiffAt, by simp, by simp [show fderiv ℝ L = fun _ => L from funext fun _ => by simp]⟩

private lemma evdiff (hf : ContDiffAt ℝ ∞ f p) :
    ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ f x :=
  ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ h =>
    h.differentiableAt one_ne_zero

private lemma ddiff (hf : ContDiffAt ℝ ∞ f p) :
    DifferentiableAt ℝ (fderiv ℝ f) p :=
  (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)

lemma add (hf : Jet f p df ddf) (hg : Jet g p dg ddg) :
    Jet (fun x => f x + g x) p
      (fun v => df v + dg v) (fun v w => ddf v w + ddg v w) := by
  have h : fderiv ℝ (fun x => f x + g x) =ᶠ[𝓝 p] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [evdiff hf.smooth, evdiff hg.smooth] using fun _ => fderiv_fun_add
  refine ⟨hf.smooth.add hg.smooth, ?_, ?_⟩
  · simp [h.eq_of_nhds, hf.fst, hg.fst]
  · simp [h.fderiv_eq, fderiv_add (ddiff hf.smooth) (ddiff hg.smooth), hf.snd, hg.snd]

lemma cmul (hf : Jet f p df ddf) (c : ℝ) :
    Jet (fun x => c * f x) p
      (fun v => c * df v) (fun v w => c * ddf v w) := by
  have h : fderiv ℝ (fun x => c * f x) =ᶠ[𝓝 p] c • fderiv ℝ f :=
    (evdiff hf.smooth).mono fun _ h => fderiv_const_smul h c
  refine ⟨contDiffAt_const.mul hf.smooth, ?_, ?_⟩
  · simp [h.eq_of_nhds, hf.fst]
  · simp [h.fderiv_eq, fderiv_const_smul (ddiff hf.smooth), hf.snd]

lemma sub (hf : Jet f p df ddf) (hg : Jet g p dg ddg) :
    Jet (fun x => f x - g x) p
      (fun v => df v - dg v) (fun v w => ddf v w - ddg v w) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.cmul (-1))

lemma then_scalar (hf : Jet f p df ddf) {g : ℝ → ℝ}
    (hg : ContDiffAt ℝ ∞ g (f p)) :
    Jet (fun x => g (f x)) p
      (fun v => deriv g (f p) * df v)
      (fun v w => deriv g (f p) * ddf v w +
        deriv (deriv g) (f p) * df v * df w) := by
  have h : fderiv ℝ (fun x => g (f x)) =ᶠ[𝓝 p]
      fun x => deriv g (f x) • fderiv ℝ f x := by
    filter_upwards [evdiff hf.smooth, hf.smooth.continuousAt.eventually (evdiff hg)]
      with x hx hx'
    exact (hx'.hasDerivAt.comp_hasFDerivAt x hx.hasFDerivAt).fderiv
  refine ⟨hg.comp p hf.smooth, ?_, ?_⟩
  · simp [h.eq_of_nhds, hf.fst]
  · have hd := ((hg.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt
    have hd' : HasFDerivAt (fun x => deriv g (f x))
        (deriv (deriv g) (f p) • fderiv ℝ f p) p :=
      hd.comp_hasFDerivAt p (hf.smooth.differentiableAt (by simp)).hasFDerivAt
    rw [h.fderiv_eq, fderiv_fun_smul hd'.differentiableAt (ddiff hf.smooth), hd'.fderiv]
    simp [hf.fst, hf.snd]

lemma pull (L : E →L[ℝ] E) (hf : Jet f (L p) df ddf) :
    Jet (fun x => f (L x)) p
      (fun v => df (L v)) (fun v w => ddf (L v) (L w)) := by
  let P := (ContinuousLinearMap.compL ℝ E E ℝ).flip L
  have h : fderiv ℝ (fun x => f (L x)) =ᶠ[𝓝 p]
      P ∘ fderiv ℝ f ∘ L :=
    (L.continuous.continuousAt.eventually (evdiff hf.smooth)).mono fun x hx =>
      (hx.hasFDerivAt.comp x L.hasFDerivAt).fderiv
  refine ⟨hf.smooth.comp p L.contDiff.contDiffAt, ?_, ?_⟩
  · rw [h.eq_of_nhds]
    exact fun v => hf.fst (L v)
  · rw [h.fderiv_eq, (P.hasFDerivAt.comp p
      ((ddiff hf.smooth).hasFDerivAt.comp p L.hasFDerivAt)).fderiv]
    exact fun v w => hf.snd (L v) (L w)

end Jet

/-- Primitive, equal to the identity on `[1, ∞)` and constant on `(-∞, 0]`. -/
def bend (x : ℝ) : ℝ := 1 + ∫ t in (1:ℝ)..x, Real.smoothTransition t

open Real

private lemma bend_hd (x : ℝ) : HasDerivAt bend (smoothTransition x) x :=
  let hc := smoothTransition.continuous
  (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

lemma deriv_bend : deriv bend = smoothTransition := funext fun x => (bend_hd x).deriv

lemma bend_smooth : ContDiff ℝ ∞ bend := by
  rw [contDiff_infty_iff_deriv, deriv_bend]
  exact ⟨fun x => (bend_hd x).differentiableAt, smoothTransition.contDiff⟩

lemma bend_left {x : ℝ} (h : x ≤ 0) : bend x = bend 0 := by
  have he : Set.EqOn smoothTransition (fun _ => 0) (Set.uIcc 0 x) := by
    rw [Set.uIcc_of_ge h]
    exact fun _ hx => smoothTransition.zero_of_nonpos hx.2
  have hc := smoothTransition.continuous
  unfold bend
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0)
    (hc.intervalIntegrable _ _), intervalIntegral.integral_congr he]
  simp

lemma bend_right {x : ℝ} (h : 1 ≤ x) : bend x = x := by
  have he : Set.EqOn smoothTransition (fun _ => 1) (Set.uIcc 1 x) := by
    rw [Set.uIcc_of_le h]
    exact fun _ hx => smoothTransition.one_of_one_le hx.1
  simp [bend, intervalIntegral.integral_congr he]

/-- Positive Hessian at a point (on real vectors). -/
def Curved (f : E → ℝ) (p : E) : Prop :=
  ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) p v v

/-- Smooth regularized maximum; the second argument should be the outer layer. -/
def smoothMax (a b : ℝ) : ℝ := a + bend (b - a)

lemma smoothMax_left {a b : ℝ} (h : b ≤ a) : smoothMax a b = a + bend 0 := by
  rw [smoothMax, bend_left (sub_nonpos.mpr h)]

lemma smoothMax_right {a b : ℝ} (h : a + 1 ≤ b) : smoothMax a b = b := by
  rw [smoothMax, bend_right (by linarith)]
  ring

variable {f g : E → ℝ} {p : E}

lemma smoothMax_smooth (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => smoothMax (f x) (g x)) :=
  hf.add (bend_smooth.comp (hg.sub hf))

private lemma positive {t a b s : ℝ} (ha : 0 < a) (hb : 0 < t → 0 < b) :
    0 < a + (smoothTransition t * (b - a) +
      deriv smoothTransition t * s * s) := by
  rw [← add_assoc, mul_assoc _ s s]
  apply add_pos_of_pos_of_nonneg _ (mul_nonneg
    smoothTransition.monotone.deriv_nonneg (mul_self_nonneg s))
  rcases le_or_gt t 0 with h|h
  · simpa [smoothTransition.zero_of_nonpos h]
  have hb' := mul_pos (smoothTransition.pos_of_pos h) (hb h)
  have ha' := mul_nonneg (sub_nonneg.mpr (smoothTransition.le_one t)) ha.le
  linarith

/-- A strictly convex core and a faster-growing outer layer, which need only be
strictly convex where higher than the core, can be combined via `more`. -/
lemma curved_smoothMax (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf' : Curved f p) (hg' : f p < g p → Curved g p) :
    Curved (fun x => smoothMax (f x) (g x)) p := by
  intro v hv
  have jf := Jet.actual (p := p) hf.contDiffAt
  have jg := Jet.actual (p := p) hg.contDiffAt
  unfold smoothMax
  rw [(jf.add ((jg.sub jf).then_scalar bend_smooth.contDiffAt)).snd, deriv_bend]
  exact positive (hf' v hv) fun h => hg' (sub_pos.mp h) v hv

end Yamabe.Surgery.ToricCorner.Center

open scoped ContDiff Matrix
open Filter Topology

namespace Yamabe.Surgery.ToricCorner.Center

/-- Hessian geometry: squared norm of a momentum vector is the Hessian quadratic
form; the scalar companion is the Legendre transform. -/
def geometry (f : Vec → ℝ) (p : Vec) : MetricCoefficients :=
  (fun i j => fderiv ℝ (fderiv ℝ f) p (Pi.single i 1) (Pi.single j 1),
   fderiv ℝ f p p - f p)

variable {f g : Vec → ℝ} {p : Vec}

lemma geometry_congr (h : f =ᶠ[𝓝 p] g) : geometry f =ᶠ[𝓝 p] geometry g := by
  filter_upwards [h, h.fderiv (𝕜 := ℝ), (h.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)] with x h₁ h₂ h₃
  rw [geometry, geometry, h₃, h₂, h₁]

lemma geometry_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (geometry f) := by
  have h := hf.fderiv_right (m := ∞) (by simp)
  have h' := h.fderiv_right (m := ∞) (by simp)
  unfold geometry
  exact (contDiff_pi.mpr fun _ => contDiff_pi.mpr fun _ =>
    (h'.clm_apply contDiff_const).clm_apply contDiff_const).prodMk
    ((h.clm_apply contDiff_id).sub hf)

private lemma recompose (v : Vec) : ∑ i, v i • (Pi.single i 1 : Vec) = v := by
  simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]

private lemma bilinear (v w : Vec) :
    v ⬝ᵥ ((geometry f p).matrix *ᵥ w) = fderiv ℝ (fderiv ℝ f) p v w := by
  conv_rhs =>
    rw [← recompose v, map_sum, sum_apply]
    simp only [map_smul, smul_apply]
    rw [← recompose w]
  simp [dotProduct, Matrix.mulVec, MetricCoefficients.matrix, geometry, mul_comm]

private lemma minimumSmoothness : minSmoothness ℝ 2 ≤ ∞ := by simp

lemma geometry_symm (hf : ContDiff ℝ ∞ f) (p : Vec) : (geometry f p).matrix.IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  exact hf.contDiffAt.isSymmSndFDerivAt minimumSmoothness (Pi.single j 1) (Pi.single i 1)

lemma geometry_good (hf : ContDiff ℝ ∞ f) : (geometry f p).IsPositive ↔ Curved f p := by
  have h : (geometry f p).matrix.IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial]
    exact hf.contDiffAt.isSymmSndFDerivAt minimumSmoothness _ _
  rw [MetricCoefficients.IsPositive, Matrix.posDef_iff_dotProduct_mulVec, and_iff_right h]
  simp only [star_trivial, bilinear, Curved]

def matrixMap (A : Mat) : Vec →L[ℝ] Vec :=
  A.mulVecLin.toContinuousLinearMap

lemma matrixMap_apply (A : Mat) (p : Vec) : matrixMap A p = A *ᵥ p := rfl

/-- Potentials are scalar under coordinate changes of absolute determinant one. -/
lemma geometry_transition (hf : ContDiff ℝ ∞ f) (A : Mat) (ha : |A.det| = 1) :
    geometry (fun q => f (A *ᵥ q)) = pullCoord A (geometry f) := by
  funext p
  have h := (Jet.actual hf.contDiffAt).pull (p := p) (matrixMap A)
  simp only [matrixMap_apply] at h
  apply Prod.ext
  · funext i j
    change fderiv ℝ (fderiv ℝ _) p _ _ = (Aᵀ * (geometry f (A *ᵥ p)).matrix * A) i j
    rw [h.snd, ← bilinear, ← Matrix.vecMul_transpose A (Pi.single i 1),
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      single_dotProduct, Matrix.mulVec_single]
    simp
  · change fderiv ℝ _ p p - _ =
      fderiv ℝ f (A *ᵥ p) (A *ᵥ p) - _ - Real.log A.det
    rw [h.fst, ← Real.log_abs, ha, Real.log_one, sub_zero]

lemma geometry_defect (hf : ContDiff ℝ ∞ f) (p : Vec) :
    defectVec (geometry f) p = 0 := by
  have hd := hf.fderiv_right (m := ∞) (by simp)
  have h := (((hd.differentiable (by simp) p).hasFDerivAt.clm_apply (hasFDerivAt_id _)).sub
    (hf.differentiable (by simp) p).hasFDerivAt).fderiv
  rw [defectVec, sub_eq_zero]
  funext i
  change fderiv ℝ ((fun x => fderiv ℝ f x (id x)) - f) p _ = _
  rw [h]
  simpa using (bilinear (f := f) (p := p) (Pi.single i 1) p).symm

private lemma grad_geometry (hf : ContDiff ℝ ∞ f) (p : Vec) (i j k : Fin 2) :
    grad2 (fun q => (geometry f q).1 i j) p k =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p
        (Pi.single k 1) (Pi.single j 1) (Pi.single i 1) := by
  let eval := (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : Vec)).comp
    (ContinuousLinearMap.apply ℝ (Vec →L[ℝ] ℝ) (Pi.single j 1 : Vec))
  have e : (fun q => (geometry f q).1 i j) = eval ∘ fderiv ℝ (fderiv ℝ f) :=
    funext fun _ => hf.contDiffAt.isSymmSndFDerivAt minimumSmoothness _ _
  have hd := (hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  rw [grad2, e, (eval.hasFDerivAt.comp p (hd.differentiable (by simp) p).hasFDerivAt).fderiv]
  rfl

lemma geometry_curl (hf : ContDiff ℝ ∞ f) (p : Vec) :
    curlVec (geometry f) p = 0 := by
  have hd := hf.fderiv_right (m := ∞) (by simp)
  funext i
  rw [curlVec, grad_geometry hf, grad_geometry hf, hd.contDiffAt.isSymmSndFDerivAt minimumSmoothness
      (Pi.single 0 1) (Pi.single 1 1)]
  simp

lemma geometry_P (hf : ContDiff ℝ ∞ f) (p : Vec) : normalizedCurl (geometry f) p = 0 := by
  simp [normalizedCurl, geometry_curl hf, MetricCoefficients.angularNorm]

lemma geometry_Q (hf : ContDiff ℝ ∞ f) (p : Vec) : defectNorm (geometry f) p = 0 := by
  simp [defectNorm, geometry_defect hf, MetricCoefficients.angularNorm]

end Yamabe.Surgery.ToricCorner.Center

end

end

end OAI
