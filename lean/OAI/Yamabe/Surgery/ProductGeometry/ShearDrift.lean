module

public import OAI.Yamabe.Surgery.ToricCorner.ExceptionalProfile
public import OAI.Yamabe.Surgery.ProductGeometry.ShearMap
public import OAI.Yamabe.Manifolds.Gram.Forms
public import OAI.Yamabe.NormedInstances.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace OAI

/-!
# Pointwise geometry of the shear metric interpolation

 Warp f governs the interpolation.
The metric uses the tangent maps tilt and d(drift) with the normal
and transverse recipes, respectively.
-/

/-!
## Estimates for turning off a shear

Scalar analysis ingredient: use a compactly supported momentum
warp at pin scale. The failure to be linear, measured in the pinned
geometry, is uniformly of order the pin scale.
-/

namespace Yamabe.Surgery.ProductGeometry.Shear

noncomputable section

open ToricCorner Filter Topology
open scoped ContDiff

public structure Warp (s C : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  size (p : ℝ) : |f p| ≤ s * C
  slope (p : ℝ) : |deriv f p| ≤ C
  gap (p : ℝ) : |f p - p * deriv f p| ≤ s * C
  bend (p : ℝ) : |deriv (deriv f) p / ExceptionalProfile.U s p| ≤ s * C

@[expose] public def rescale (w : ℝ → ℝ) (s p : ℝ) : ℝ := s * w (p / s)

variable {w : ℝ → ℝ}

public lemma rescale_deriv (hw : ContDiff ℝ ∞ w) {s : ℝ} (hs : 0 < s) :
    deriv (rescale w s) = fun p => deriv w (p / s) := by
  funext p
  convert! (((hw.differentiable (by simp) _).hasDerivAt.comp p
    ((hasDerivAt_id' p).div_const s)).const_mul s).deriv using 1
  field_simp

public lemma rescale_warp (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s, 0 < s → Warp s C (rescale w s) := by
  have hd := (contDiff_infty_iff_deriv.mp hw).2
  have hd' := (contDiff_infty_iff_deriv.mp hd).2
  obtain ⟨b,hb⟩ := hw.continuous.bounded_above_of_compact_support hc
  obtain ⟨d,hd1⟩ := hd.continuous.bounded_above_of_compact_support hc.deriv
  obtain ⟨g,hg⟩ := (hw.continuous.sub (continuous_id.mul hd.continuous))
    |>.bounded_above_of_compact_support (hc.sub hc.deriv.mul_left)
  obtain ⟨e,he⟩ := (hd'.continuous.mul
    (ExceptionalProfile.j_contDiff.continuous.inv₀ (fun z => (ExceptionalProfile.j_pos z).ne')))
    |>.bounded_above_of_compact_support hc.deriv.deriv.mul_right
  let C := max 1 (max (max b d) (max g e))
  obtain ⟨h1,⟨h2,h3⟩,h4,h5⟩ :
      1 ≤ C ∧ (b ≤ C ∧ d ≤ C) ∧ g ≤ C ∧ e ≤ C := by
    simpa only [max_le_iff] using
      (le_refl (max 1 (max (max b d) (max g e))) : _ ≤ C)
  refine ⟨C,h1,fun s hs => ?_⟩
  constructor
  · unfold rescale; fun_prop
  · intro p; rw [rescale, abs_mul, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left ((hb _).trans h2) hs.le
  · intro p; rw [rescale_deriv hw hs]
    exact (hd1 _).trans h3
  · intro p
    rw [rescale_deriv hw hs, rescale,
      show s * w (p/s) - p * deriv w (p/s) = s * (w (p/s) - (p/s) * deriv w (p/s)) by
        field_simp, abs_mul, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left ((hg (p/s)).trans h4) hs.le
  · intro p
    have h : deriv (deriv (rescale w s)) p / ExceptionalProfile.U s p =
        s * (deriv (deriv w) (p/s) * (ExceptionalProfile.j (p/s))⁻¹) := by
      have hd2 : deriv (fun x => deriv w (x/s)) p = deriv (deriv w) (p/s) * (1/s) :=
        ((hd.differentiable (by simp) _).hasDerivAt.comp p
          ((hasDerivAt_id' p).div_const s)).deriv
      rw [rescale_deriv hw hs, hd2, ExceptionalProfile.U]
      field_simp
    rw [h, abs_mul, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left ((he (p/s)).trans h5) hs.le

public lemma tendsto_rescale (hw : Continuous w) (hc : HasCompactSupport w)
    {ι : Type*} {l : Filter ι} {s : ι → ℝ} (hs : Tendsto s l (𝓝 0)) (p : ι → ℝ) :
    Tendsto (fun i => rescale w (s i) (p i)) l (𝓝 0) := by
  obtain ⟨b,hb⟩ := hw.bounded_above_of_compact_support hc
  apply squeeze_zero_norm (a := fun i => ‖s i‖ * b)
  · intro i
    rw [rescale,norm_mul]
    gcongr; exact hb _
  · simpa using hs.norm.mul_const b

end
end Yamabe.Surgery.ProductGeometry.Shear

/-!
## The corrected transverse plane

At a point the interpolated shear data split the tangent space into
two planes. Transverse projection comes from an actual smooth map
(`drift`, the transverse Hamiltonian shift); normal projection is
the tangent map `tilt`. This section contains the area computation.
-/

noncomputable section
namespace Yamabe.Surgery.ProductGeometry.Shear

open Manifolds Filter Topology
open scoped ContDiff

variable {X : Type*} [TopologicalSpace X] [Space X] [Model X (ℝ × ℝ)]
variable {w : X → Alternating (ℝ × ℝ) ℝ 2} {a : X → UnitAddCircle}

public abbrev Four := Plane × Plane

@[expose] public def da (a : X → UnitAddCircle) (z : Collar X) : Four →L[ℝ] ℝ :=
  (diff a z.2).comp (.snd ℝ _ _)

@[expose] public def tilt (a : X → UnitAddCircle) (c : ℝ) (z : Collar X) :
    Four →L[ℝ] Plane :=
  ContinuousLinearMap.fst ℝ _ _ +
    (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (c • da a z)

public lemma tilt_apply (a : X → UnitAddCircle) (c : ℝ) (z : Collar X) (v : Four) :
    tilt a c z v = (v.1.1, v.1.2 + c * diff a z.2 v.2) :=
  Prod.ext (add_zero _) rfl

@[expose] public def momentum (z : Collar X) : ℝ := z.1.1

@[expose] public def probe (f : ℝ → ℝ) (z : Collar X) : ℝ × X :=
  (f z.1.1, z.2)

@[expose] public def drift (w : X → Alternating Plane ℝ 2) (a : X → UnitAddCircle)
    (f : ℝ → ℝ) : Collar X → X :=
  hflow w a ∘ probe f

variable {f : ℝ → ℝ} {z : Collar X}

omit [Model X (ℝ × ℝ)] in
public lemma smoothAt_momentum : SmoothAt ⊤ momentum z := smoothAt_fst.fst

omit [Model X (ℝ × ℝ)] in
public lemma smoothAt_probe (hf : ContDiff ℝ ∞ f) : SmoothAt ⊤ (probe f) z :=
  ((SmoothAt.of_contDiff hf).comp smoothAt_fst.fst).prodMk smoothAt_snd

variable [RegularModel X ⊤]

public lemma diff_momentum (z : Collar X) (v : Four) :
    diff momentum z v = v.1.1 := by
  rw [show momentum = Prod.fst ∘ Prod.fst from rfl, diff_comp smoothAt_fst smoothAt_fst,
    diff_prod1, diff_prod1]
  rfl

public lemma diff_profile (hf : SmoothAt ⊤ f z.1.1) (v : Four) :
    diff (f ∘ momentum) z v = deriv f z.1.1 * v.1.1 := by
  rw [df_chain (f := momentum) (x := z) hf smoothAt_momentum, diff_momentum, diff_selfModel]
  exact (fderiv_eq_smul_deriv _).trans (mul_comm _ _)

public structure DriftBounds (w : X → Alternating Plane ℝ 2) (a : X → UnitAddCircle)
    (f : ℝ → ℝ) (z : Collar X) : Prop where
  sa : SmoothAt ⊤ (drift w a f) z
  chain (v : Four) : diff (drift w a f) z v =
    diff (hflow w a) (probe f z) (deriv f z.1.1 * v.1.1, v.2)
  area (u v : Four) :
    det (tilt a (deriv f z.1.1) z u) (tilt a (deriv f z.1.1) z v) +
      w (drift w a f z) ![diff (drift w a f) z u, diff (drift w a f) z v] =
        det u.1 v.1 + w z.2 ![u.2,v.2]
  angle (v : Four) : diff a (drift w a f z) (diff (drift w a f) z v) = da a z v

private lemma diff_probe (hf : ContDiff ℝ ∞ f) (v : Four) :
    diff (probe f) z v = (deriv f z.1.1 * v.1.1, v.2) := by
  have hs : SmoothAt ⊤ (f ∘ momentum) z := (SmoothAt.of_contDiff hf).comp smoothAt_momentum
  change diff (fun y => ((f ∘ momentum) y,y.2)) z v = _
  rw [diff_prodMk (hs.of_le le_top) smoothAt_snd, diff_prod2]
  exact Prod.ext (diff_profile (SmoothAt.of_contDiff hf) v) rfl

private lemma goodDrift (ha : Smooth ⊤ a) (hf : ContDiff ℝ ∞ f)
    (hs : SmoothAt ⊤ (hflow w a) (probe f z)) (hc : ∀ᶠ p in 𝓝 (probe f z), Conserves w a p) :
    DriftBounds w a f z := by
  have hp := smoothAt_probe (z := z) hf
  have hd : SmoothAt ⊤ (drift w a f) z := hs.comp hp
  have chain (v : Four) : diff (drift w a f) z v =
      diff (hflow w a) (probe f z) (deriv f z.1.1 * v.1.1, v.2) := by
    rw [drift, df_chain hs hp, diff_probe hf]
  refine ⟨hd, chain, ?_, ?_⟩
  · intro u v
    rw [tilt_apply, tilt_apply, chain, chain]
    change _ + w (hflow w a (probe f z)) _ = _
    rw [hc.self_of_nhds.area]
    simp only [det, probe]
    ring
  · intro v
    have e : a ∘ drift w a f =ᶠ[𝓝 z] a ∘ Prod.snd :=
      hp.continuousAt.eventually (hc.mono (fun _ h => h.angle))
    rw [← df_chain (ha _) hd, diff_congr e, df_chain (ha _) smoothAt_snd, diff_prod2]
    rfl

variable {ι : Type*} {l : Filter ι} {s : ι → ℝ} {zs : ι → Collar X} {x : X}
variable {b : ℝ → ℝ}

omit [Space X] [Model X (ℝ × ℝ)] [RegularModel X ⊤] in
public lemma tendsto_probe (hb : Continuous b) (hc : HasCompactSupport b)
    (hs : Tendsto s l (𝓝 0)) (hx : Tendsto (fun i => (zs i).2) l (𝓝 x)) :
    Tendsto (fun i => probe (rescale b (s i)) (zs i)) l (𝓝 (0,x)) :=
  (tendsto_rescale hb hc hs (fun i => (zs i).1.1)).prodMk_nhds hx

public lemma Darboux.limit_drift [T2Space X] (hw : Darboux w) (ha : Smooth ⊤ a)
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b)
    (hs : Tendsto s l (𝓝 0)) (hx : Tendsto (fun i => (zs i).2) l (𝓝 x)) :
    Tendsto (fun i => drift w a (rescale b (s i)) (zs i)) l (𝓝 x) ∧
      (∀ᶠ i in l, DriftBounds w a (rescale b (s i)) (zs i)) := by
  have hp := tendsto_probe hb.continuous hc hs hx
  obtain ⟨hd,hd'⟩ := hw.local_hflow ha x
  have hm := hd.continuousAt.tendsto.comp hp
  rw [hflow, flow_zero] at hm
  exact ⟨hm,(hp.eventually (hd.eventually.and hd'.eventually_nhds)).mono fun i h =>
    goodDrift ha (by unfold rescale; fun_prop) h.1 h.2⟩

end Yamabe.Surgery.ProductGeometry.Shear
end

/-!
## Corrected transverse momentum on the cusp overlap
-/

noncomputable section
namespace Yamabe.Surgery.ProductGeometry.Shear

open Manifolds Filter Topology
open scoped ContDiff

@[expose] public def corrected (d : ℝ) (f : ℝ → ℝ) (z : Collar Cyl) : Cyl :=
  (z.2.1 - d * f z.1.1, z.2.2)

variable {f : ℝ → ℝ}

private def subCLM (d : ℝ) : Plane →L[ℝ] ℝ :=
  .fst ℝ ℝ ℝ - d • ContinuousLinearMap.snd ℝ ℝ ℝ

public lemma smoothAt_corrected (d : ℝ) (hf : ContDiff ℝ ∞ f) (z : Collar Cyl) :
    SmoothAt ⊤ (corrected d f) z :=
  ((SmoothAt.of_contDiff (subCLM d).contDiff).comp
    (smoothAt_snd.fst.prodMk ((SmoothAt.of_contDiff hf).comp smoothAt_momentum))).prodMk smoothAt_snd.snd

public lemma diff_corrected (d : ℝ) (hf : ContDiff ℝ ∞ f) (z : Collar Cyl) (v : Four) :
    diff (corrected d f) z v =
      (v.2.1 - d * (deriv f z.1.1 * v.1.1), v.2.2) := by
  have h1 : SmoothAt 1 (Prod.fst ∘ Prod.snd) z := smoothAt_snd.fst
  have h2 : SmoothAt 1 (Prod.snd ∘ Prod.snd) z := smoothAt_snd.snd
  have hf' : SmoothAt 1 (f ∘ momentum) z :=
    ((SmoothAt.of_contDiff hf).comp smoothAt_momentum).of_le le_top
  have h := h1.prodMk hf'
  change diff (fun z =>
    (((subCLM d) ∘ (fun z => ((Prod.fst ∘ Prod.snd) z, (f ∘ momentum) z))) z,
      (Prod.snd ∘ Prod.snd) z)) z v = _
  rw [diff_prodMk ((SmoothAt.of_contDiff (subCLM d).contDiff).comp h) h2,
    diff_comp (SmoothAt.of_contDiff (subCLM d).contDiff) h, diff_prodMk h1 hf',
    diff_comp smoothAt_fst smoothAt_snd, diff_comp smoothAt_snd smoothAt_snd,
    diff_prod1, diff_prod2, diff_prod2, diff_selfModel, ContinuousLinearMap.fderiv]
  change (v.2.1 - d * diff (f ∘ momentum) z v, v.2.2) = _
  rw [diff_profile (SmoothAt.of_contDiff hf)]

variable {ι : Type*} {l : Filter ι} {s : ι → ℝ}
  {z : ι → Collar Cyl} {q : Cyl} {b : ℝ → ℝ}

public lemma tendsto_corrected (d : ℝ) (hb : Continuous b) (hc : HasCompactSupport b)
    (hs : Tendsto s l (𝓝 0)) (hz : Tendsto (fun i => (z i).2) l (𝓝 q)) :
    Tendsto (fun i => corrected d (rescale b (s i)) (z i)) l (𝓝 q) := by
  have h := tendsto_rescale hb hc hs (fun i => (z i).1.1)
  simpa [corrected] using
    ((continuousAt_fst.tendsto.comp hz).sub (h.const_mul d)).prodMk_nhds
      (continuousAt_snd.tendsto.comp hz)

variable {X : Type*} [TopologicalSpace X] [Space X] [Model X (ℝ × ℝ)]
variable {w : X → Alternating (ℝ × ℝ) ℝ 2} {a : X → UnitAddCircle}
variable [RegularModel X ⊤] [T2Space X]

public lemma correction (hw : Darboux w) (ha : Smooth ⊤ a)
    (g : Cyl → X) (d : ℤ) (c : UnitAddCircle)
    (hg : SmoothAt ⊤ g q) (hgw : ∀ᶠ y in 𝓝 q, Sends (w (g y)) (diff g y))
    (hga : ∀ᶠ y in 𝓝 q, a (g y) = d • y.2 + c)
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b)
    (hs : Tendsto s l (𝓝 0)) (hz : Tendsto (fun i => (z i).2) l (𝓝 q)) :
    ∀ᶠ i in l, drift w a (rescale b (s i)) ∘ Prod.map id g =ᶠ[𝓝 (z i)]
      g ∘ corrected d (rescale b (s i)) := by
  have h := hflow_cuff hw ha g d c hg hgw hga
  have ht := tendsto_probe (zs := z) hb.continuous hc hs hz
  filter_upwards [ht.eventually h.eventually_nhds] with i hi
  have hp : SmoothAt ⊤ (probe (rescale b (s i))) (z i) :=
    smoothAt_probe (by unfold rescale; fun_prop)
  exact hp.continuousAt.eventually hi

end Yamabe.Surgery.ProductGeometry.Shear
end

/-!
## Pointwise metric estimates for sheared collars
-/

namespace Yamabe.Surgery.ProductGeometry.Shear

open Manifolds
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {X : Type*} [TopologicalSpace X] [Space X] [Model X (ℝ × ℝ)]
variable {w : X → Alternating (ℝ × ℝ) ℝ 2} {a : X → UnitAddCircle}

@[expose] public def Moving (w : X → Alternating Plane ℝ 2) (a : X → UnitAddCircle)
    (m g : X → Gram Plane) (K : ℝ) (p : ℝ × X) : Prop :=
  ∀ v, g (hflow w a p) (diff (hflow w a) p v) (diff (hflow w a) p v) ≤
    K * (v.1 ^ 2 + m p.2 v.2 v.2)

@[expose] public def HasAngularDerivativeBound (a : X → UnitAddCircle) (g : X → Gram Plane)
    (L : ℝ) (x : X) : Prop :=
  ∀ v, diff a x v ^ 2 ≤ L * g x v v

variable {f : ℝ → ℝ} {z : Collar X} {m g : X → Gram Plane} {K L : ℝ}

@[expose] public noncomputable def driftMetric (w : X → Alternating Plane ℝ 2) (a : X → UnitAddCircle)
    (g : X → Gram Plane) (f : ℝ → ℝ) (z : Collar X) : Gram Four :=
  (g (drift w a f z)).pull (diff (drift w a f) z)

public lemma DriftBounds.slow (hd : DriftBounds w a f z)
    (h : HasAngularDerivativeBound a g L (drift w a f z)) (v : Four) :
    da a z v ^ 2 ≤ L * driftMetric w a g f z v v := by
  rw [← hd.angle v]
  exact h _

private lemma moving (hd : DriftBounds w a f z) (h : Moving w a m g K (probe f z)) (v : Four) :
    driftMetric w a g f z v v ≤ K * ((deriv f z.1.1 * v.1.1)^2 + m z.2 v.2 v.2) := by
  change g _ (diff (drift w a f) z v) (diff (drift w a f) z v) ≤ _
  rw [hd.chain v]
  exact h _

private lemma metric_split (N : Gram Plane) (t : Four →L[ℝ] Plane)
    (T : Gram Four) (v : Four) :
    (N.pull t + T) v v = N (t v) (t v) + T v v := rfl

variable {s C : ℝ} {gN : Gram Plane} {g₀ : Gram Four}

public lemma DriftBounds.hardy_normal {B : ℝ} (hd : DriftBounds w a f z)
    (hk : 1 ≤ K) (hm : Moving w a m g K (probe f z))
    (hf : Warp s C f) (hp : |z.1.1| ≤ 1)
    (he : g₀ = gN.pull (tilt a (deriv f z.1.1) z) + driftMetric w a g f z)
    (hN : ∀ v, z.1.1 ^ 2 * gN v v ≤ B * ‖v‖^2) (v : Plane) :
    z.1.1 ^ 2 * g₀ (v,0) (v,0) ≤ (B + K * C^2) * ‖v‖^2 := by
  have hv : tilt a (deriv f z.1.1) z (v,0) = v := by simp [tilt_apply]
  rw [he, add_mul, metric_split, hv, mul_add]
  refine add_le_add (hN _) ?_
  have h := moving hd hm (v,0)
  simp only [map_zero, add_zero] at h
  have hk0 : 0 ≤ K := zero_le_one.trans hk
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
  rw [mul_pow, mul_assoc K (C^2)]
  apply (mul_le_of_le_one_left (by positivity) (by simpa using sq_le_sq.mpr (hp.trans (le_abs_self 1)))).trans
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (sq_le_sq.mpr ((hf.slope _).trans (le_abs_self _)))
      (sq_le_sq.mpr ((norm_fst_le v).trans (le_abs_self _)))
      (sq_nonneg _) (sq_nonneg _)) hk0

public lemma sq_gap_bound {p : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hp : |p| ≤ 1) :
    (ToricCorner.ExceptionalProfile.U s p)⁻¹ ≤ 2 := by
  have h := inv_anti₀ (by positivity) (ToricCorner.ExceptionalProfile.U_lower hs p)
  rw [inv_inv] at h
  exact h.trans (by nlinarith [sq_abs p, abs_nonneg p])

public lemma DriftBounds.hardy_transverse (hd : DriftBounds w a f z)
    (hl : 1 ≤ L)
    (hm : Moving w a m g K (probe f z)) (ha : HasAngularDerivativeBound a g L (drift w a f z))
    (hf : Warp s C f)
    (he : g₀ = gN.pull (tilt a (deriv f z.1.1) z) + driftMetric w a g f z)
    (hN : ∀ r, gN (0,r) (0,r) ≤ 2 * r^2) (v : Plane) :
    g₀ (0,v) (0,v) ≤ (2 * C^2 * L * K + K) * m z.2 v v := by
  have hv : tilt a (deriv f z.1.1) z (0,v) = (0, deriv f z.1.1 * da a z (0,v)) := by
    rw [tilt_apply]; exact Prod.ext rfl (zero_add _)
  have ht := moving hd hm (0,v)
  simp only [Prod.fst_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add] at ht
  rw [he, add_mul, metric_split, hv]
  refine add_le_add ((hN _).trans ?_) ht
  have hs := (hd.slow ha (0,v)).trans
    (mul_le_mul_of_nonneg_left ht (zero_le_one.trans hl))
  simp only [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (sq_le_sq.mpr ((hf.slope _).trans (le_abs_self _)))
      hs (sq_nonneg _) (sq_nonneg _)) (by norm_num)

end Yamabe.Surgery.ProductGeometry.Shear

end OAI
