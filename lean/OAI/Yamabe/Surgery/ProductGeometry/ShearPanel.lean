module

public import OAI.Yamabe.Surgery.ProductGeometry.ShearedCoframe
public import OAI.Yamabe.Surgery.ToricCorner.ShearStatic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import OAI.Yamabe.Surgery.ProductGeometry.CollarsSourceProperties
public import OAI.Yamabe.Surgery.ProductGeometry.SurfacePants
public import OAI.Yamabe.Surgery.Pants.Geometry
public import OAI.Yamabe.Surgery.Seam.Rotation

namespace OAI

/-!
# Warp at pin scale and endpoints
-/

public section

noncomputable section

namespace Yamabe.Surgery.ProductGeometry.Shear
open Manifolds Filter Topology
open scoped Yamabe.NormedInstances ContDiff
set_option maxSynthPendingDepth 8

abbrev scaledShear := rescale ToricCorner.wave

lemma scaledShear_smooth (s : ℝ) : ContDiff ℝ ∞ (scaledShear s) := by
  have := ToricCorner.wave_contDiff
  unfold scaledShear rescale
  fun_prop

variable {s : ℝ}

lemma scaledShear_deriv (hs : 0 < s) (p : ℝ) :
    deriv (scaledShear s) p = deriv ToricCorner.wave (p/s) := by
  rw [scaledShear, rescale_deriv ToricCorner.wave_contDiff hs]

lemma scaledShear_in (hs : 0 < s) : scaledShear s =ᶠ[𝓝 0] id := by
  have hw := ToricCorner.wave_eventuallyEq (z := (0/s)) (by simp; linarith [ToricCorner.ExceptionalProfile.cut_one])
  have ht : ContinuousAt (fun p : ℝ => p/s) 0 := by fun_prop
  filter_upwards [ht.eventually hw] with p hp
  simp [scaledShear, rescale, hp]
  field_simp

lemma scaledShear_out (hs : 0 < s) {p : ℝ} (hp : 3*ToricCorner.ExceptionalProfile.cut*s ≤ p) :
    scaledShear s =ᶠ[𝓝 p] fun _ => 0 := by
  have hw := ToricCorner.wave_eventuallyEq_zero (z := p/s)
    (((le_div_iff₀ hs).mpr hp).trans (le_abs_self _))
  have ht : ContinuousAt (fun p : ℝ => p/s) p := by fun_prop
  filter_upwards [ht.eventually hw] with q hq
  rw [scaledShear,rescale,hq,mul_zero]

lemma scaledShear_band :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ p : ℝ, s ^ (0.6 : ℝ) ≤ p →
      s < p ∧ scaledShear s =ᶠ[𝓝 p] fun _ => 0 := by
  have ht := tendsto_rpow_neg_nhdsGT_zero (y := 0.6-1) (by norm_num)
  filter_upwards [self_mem_nhdsWithin, ht.eventually (eventually_ge_atTop (3*ToricCorner.ExceptionalProfile.cut))]
    with s (hs : 0 < s) h
  intro p hp
  rw [Real.rpow_sub_one hs.ne', le_div_iff₀ hs] at h
  have hc : 1 < 3*ToricCorner.ExceptionalProfile.cut := by linarith [ToricCorner.ExceptionalProfile.cut_one]
  exact ⟨(lt_mul_of_one_lt_left hs hc).trans_le (h.trans hp), scaledShear_out hs (h.trans hp)⟩

variable {X : Type*} [TopologicalSpace X] {z : X}

/-- ExceptionalProfile scale tending to zero independently of position. -/
abbrev regime (z : X) := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 z

lemma scale_pos : ∀ᶠ p in regime z, 0 < p.1 :=
  tendsto_fst.eventually self_mem_nhdsWithin

lemma scale_limit : Tendsto Prod.fst (regime z) (𝓝 0) :=
  tendsto_fst.mono_right nhdsWithin_le_nhds

lemma regime_germ {P : ℝ × X → Prop} (h : ∀ᶠ p in regime z, P p) :
    ∀ᶠ p in regime z, ∀ᶠ y in 𝓝 p.2, P (p.1,y) := by
  obtain ⟨_,hs,_,ht,h⟩ := eventually_prod_iff.mp h
  exact eventually_prod_iff.mpr
    ⟨_,hs,_,ht.eventually_nhds, fun {_} ha {_} hb => hb.mono fun _ => h ha⟩

end Yamabe.Surgery.ProductGeometry.Shear

end
end
end OAI

namespace OAI

/-!
# The cusp overlap

In transverse cuff coordinates where the shear angle has constant
slope `d`, identify the pair of surface calibration factors of the pulled-back
recipe, and their coframe/potential. This will let us prove `ShearLaw`
(with parameter `-d`).
-/

@[expose] public section

noncomputable section

namespace Yamabe.Surgery.ProductGeometry.Shear
open Manifolds Filter Topology
open scoped Yamabe.NormedInstances ContDiff
set_option maxSynthPendingDepth 8

open CollarSystem

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Plane]
variable (w : X → Alternating Plane ℝ 2) (a : X → UnitAddCircle) (data : X → SurfaceCalibration Plane)
variable (g : Cyl → X) (d s : ℝ) (z : Pair)

abbrev collarMap (g : Cyl → X) : Pair → Collar X := Prod.map id g

abbrev adjust (d s : ℝ) : Pair → Cyl := corrected d (scaledShear s)

def cuspE (y : Cyl) : Alternating Plane ℂ 1 :=
  complexPair ((hyperH 0 y.1)⁻¹ • Cyl.dp) (hyperH 0 y.1 • Cyl.dt)

def cuspA (y : Cyl) : Alternating Plane ℝ 1 :=
  y.1 • Cyl.dt

def cuspData (y : Cyl) : SurfaceCalibration Plane := cusp y.1

abbrev overlap (z : Pair) : SignedCalibration Four :=
  SignedCalibration.pullField (collarMap g) (patch w a data s (scaledShear s)) z

abbrev pairOverlap (z : Pair) : SignedCalibration Four :=
  SurfaceCalibration.pair
    (SurfaceCalibration.pullField (collarMap g) (normal a s (scaledShear s)) z)
    (SurfaceCalibration.pullField (adjust d s) cuspData z)

structure Alignment : Prop where
  smoothAt_collarMap : SmoothAt ⊤ (collarMap g) z
  pos : 0 < (adjust d s z).1
  patch : overlap w a data g s z = pairOverlap a g d s z
  frameE : shearFrameE (-d) s z = pullForm (collarMap g) (frame a s (scaledShear s)) z
  frameF : shearFrameF (-d) s z = pullForm (adjust d s) cuspE z
  potential : ToricCorner.alpha (ToricCorner.momentum z) =
    pullForm (collarMap g) (potential a (scaledShear s)) z + pullForm (adjust d s) cuspA z

lemma smoothAt_adjust : SmoothAt ⊤ (adjust d s) z :=
  smoothAt_corrected _ (scaledShear_smooth s) _

lemma Alignment.q {w : X → Alternating Plane ℝ 2} {a : X → UnitAddCircle}
    {data : X → SurfaceCalibration Plane} {g : Cyl → X} {d s : ℝ} {z : Pair}
    (h : Alignment w a data g d s z) :
    (overlap w a data g s z).weight = (pinchedCollar s z.1.1).weight := by
  rw [h.patch]
  exact mul_one _

variable {w a data g d s z}
variable [RegularModel X ⊤]

private lemma overlap_eq
    (hb : SmoothAt ⊤ (collarMap g) z)
    (hd : SmoothAt ⊤ (drift w a (scaledShear s)) (collarMap g z))
    (hg : SmoothAt ⊤ g (adjust d s z))
    (he : drift w a (scaledShear s) ∘ collarMap g =ᶠ[𝓝 z] g ∘ adjust d s)
    (hc : SurfaceCalibration.pullField g data (adjust d s z) = cuspData (adjust d s z)) :
    overlap w a data g s z = pairOverlap a g d s z := by
  rw [overlap, SignedCalibration.pullField, patch, SurfaceCalibration.pull_pair, pairOverlap]
  apply congrArg₂ (SurfaceCalibration.pair)
  · rfl
  have ds : (diff (drift w a (scaledShear s)) (collarMap g z)).comp (diff (collarMap g) z) =
      (diff g (adjust d s z)).comp (diff (adjust d s) z) := by
    rw [← diff_comp (hd.of_le le_top) (hb.of_le le_top), diff_congr he,
      diff_comp (hg.of_le le_top) ((smoothAt_adjust ..).of_le le_top)]
  have ev : drift w a (scaledShear s) (collarMap g z) = g (adjust d s z) := he.eq_of_nhds
  rw [across, SurfaceCalibration.pullField, ← SurfaceCalibration.pull_comp, ev, ds, SurfaceCalibration.pull_comp, SurfaceCalibration.pullField, ← hc]
  rfl

private lemma alignment_mk (hs : 0 < s) (hg : SmoothAt ⊤ g z.2)
    (ha : ∀ v : Plane, diff a (g z.2) (diff g z.2 v) = d * v.2)
    (hq : 0 < (adjust d s z).1)
    (hd : SmoothAt ⊤ (drift w a (scaledShear s)) (collarMap g z))
    (hg' : SmoothAt ⊤ g (adjust d s z))
    (he : drift w a (scaledShear s) ∘ collarMap g =ᶠ[𝓝 z] g ∘ adjust d s)
    (hc : SurfaceCalibration.pullField g data (adjust d s z) = cuspData (adjust d s z)) :
    Alignment w a data g d s z := by
  have hb : SmoothAt ⊤ (collarMap g) z := smoothAt_fst.prodMk (hg.comp smoothAt_snd)
  have db (v : Four) : diff (collarMap g) z v = (v.1, diff g z.2 v.2) :=
    df_over hg z.1 v
  have dc (v : Four) : diff (adjust d s) z v =
      (v.2.1 - d * (deriv (scaledShear s) z.1.1 * v.1.1), v.2.2) :=
    diff_corrected d (scaledShear_smooth s) z v
  have hdp : dp.pull (diff (collarMap g) z) = ToricCorner.dp₀ := by
    ext v; change (diff (collarMap g) z (v 0)).1.1 = (v 0).1.1; rw [db]
  have hdt : dt.pull (diff (collarMap g) z) = ToricCorner.dt₀ := by
    ext v; change (diff (collarMap g) z (v 0)).1.2 = (v 0).1.2; rw [db]
  have hda : (dA a (collarMap g z)).pull (diff (collarMap g) z) = d • ToricCorner.dt₁ := by
    ext v
    change diff a (g z.2) (diff (collarMap g) z (v 0)).2 = d * (v 0).2.2
    rw [db]; exact ha _
  have hcp : Cyl.dp.pull (diff (adjust d s) z) =
      ToricCorner.dp₁ + (-d * deriv ToricCorner.wave (z.1.1/s)) • ToricCorner.dp₀ := by
    ext v
    change (diff (adjust d s) z (v 0)).1 =
      (v 0).2.1 + (-d * deriv ToricCorner.wave (z.1.1/s)) * (v 0).1.1
    rw [dc, scaledShear_deriv hs]
    ring
  have hct : Cyl.dt.pull (diff (adjust d s) z) = ToricCorner.dt₁ := by
    ext v; change (diff (adjust d s) z (v 0)).2 = (v 0).2.2; rw [dc]
  have hH : hyperH 0 (adjust d s z).1 = z.2.1 + -d * ToricCorner.shearShift s z.1.1 := by
    rw [hyperH, zero_pow (by decide), add_zero, Real.sqrt_sq hq.le,
      adjust, corrected, neg_mul, ← sub_eq_add_neg]
    rfl
  refine ⟨hb, hq, overlap_eq hb hd hg' he hc, ?_, ?_, ?_⟩
  · change _ = (frame a s (scaledShear s) (collarMap g z)).pull (diff (collarMap g) z)
    rw [frame_eq, pull_complexPair, δ, Alternating.pull_smul, hdp, Alternating.pull_smul, Alternating.pull_add,
      hdt, Alternating.pull_smul, hda, smul_smul, scaledShear_deriv hs]
    dsimp only [shearFrameE]
    rw [neg_mul, neg_smul, sub_neg_eq_add, mul_comm d]
    rfl
  · change _ = (cuspE (adjust d s z)).pull (diff (adjust d s) z)
    rw [cuspE, hH, pull_complexPair, Alternating.pull_smul, hcp, Alternating.pull_smul, hct]
    rfl
  · change z.1.1 • ToricCorner.dt₀ + z.2.1 • ToricCorner.dt₁ =
      (potential a (scaledShear s) (collarMap g z)).pull (diff (collarMap g) z) +
      (cuspA (adjust d s z)).pull (diff (adjust d s) z)
    rw [potential, cuspA, Alternating.pull_add, Alternating.pull_smul, hdt, Alternating.pull_smul, hda,
      Alternating.pull_smul, hct, smul_smul, add_assoc, ← add_smul]
    congr 2
    change z.2.1 = scaledShear s z.1.1 * d + (z.2.1 - d * scaledShear s z.1.1)
    ring

lemma eventually_alignment [T2Space X] (hw : Darboux w) (ha : Smooth ⊤ a)
    (k : ℤ) (c : UnitAddCircle) (hz : 0 < z.2.1)
    (hg : SmoothAt ⊤ g z.2)
    (hgw : ∀ᶠ y in 𝓝 z.2, Sends (w (g y)) (diff g y))
    (hga : ∀ᶠ y in 𝓝 z.2, a (g y) = k • y.2 + c)
    (hc : ∀ᶠ y in 𝓝 z.2, SurfaceCalibration.pullField g data y = cuspData y) :
    ∀ᶠ p in regime z, Alignment w a data g k p.1 p.2 := by
  have ht : Tendsto (fun p => p.2.2) (regime z) (𝓝 z.2) :=
    continuousAt_snd.tendsto.comp tendsto_snd
  have hb : Tendsto (fun p => (collarMap g p.2).2) (regime z) (𝓝 (g z.2)) :=
    hg.continuousAt.tendsto.comp ht
  have hu := tendsto_corrected (z := Prod.snd) k ToricCorner.wave_contDiff.continuous
    ToricCorner.wave_hasCompactSupport scale_limit ht
  filter_upwards [scale_pos,
    ht.eventually hg.eventually, ht.eventually hga.eventually_nhds,
    (continuousAt_fst.tendsto.comp hu).eventually (lt_mem_nhds hz),
    (hw.limit_drift ha ToricCorner.wave_contDiff ToricCorner.wave_hasCompactSupport scale_limit hb).2,
    hu.eventually hg.eventually,
    correction hw ha g k c hg hgw hga ToricCorner.wave_contDiff ToricCorner.wave_hasCompactSupport scale_limit ht,
    hu.eventually hc] with p hs hg hga hq hd hg' he hc
  exact alignment_mk hs hg (cuff_da ha hg hga) hq hd.sa hg' he hc

end Yamabe.Surgery.ProductGeometry.Shear

end
end
end OAI

namespace OAI

/-!
# The recipe at an open seam

We choose the transverse data and give the matching identities.
-/

public section

noncomputable section

namespace Yamabe.Surgery.ProductGeometry.Shear
open Manifolds Filter Topology
open scoped Yamabe.NormedInstances ContDiff
set_option maxSynthPendingDepth 8

open CollarSystem

/-- Source-side recipe as a function of pin width. -/
@[expose] def panel (e : Seam) : Panels :=
  fun s => patch Pants.area e.alpha pantsStatic s (scaledShear s)

@[expose] def metric (x : Pants) : Gram Plane := (pantsStatic x).metric

lemma darboux : Darboux Pants.area := by
  intro x
  obtain ⟨f,z,h,hf⟩ := Pants.exists_fermiChart x
  exact ⟨f,z,h,hf.self_of_nhds.la,hf.mono fun _ hz => hz.area_eq⟩

lemma band (e : Seam) (z : Face) :
    ∀ᶠ p in regime z, p.1 ^ (0.6 : ℝ) ≤ p.2.1.1 →
      panel e p.1 =ᶠ[𝓝 p.2] CollarSystem.cusped := by
  filter_upwards [tendsto_fst.eventually scaledShear_band, scale_pos] with p h hs hp
  obtain ⟨hgt,hw⟩ := h _ hp
  filter_upwards [continuousAt_fst.fst.eventually (lt_mem_nhds hgt),
    continuousAt_fst.fst.eventually hw.eventually_nhds] with y hgt hw
  rw [panel, patch_outside hw, pinchedCollar_cusp hs (hgt.trans_le (le_abs_self _))]
  rfl

lemma alignment (e : Seam) (i : Fin 3) {z : Pair} (h₁ : 0 < z.2.1)
    (h₂ : z.2.1 < Seam.rotLo) :
    ∀ᶠ p in regime z,
      ∀ᶠ y in 𝓝 p.2, Alignment Pants.area e.alpha pantsStatic
        (Pants.cuff i) (e.twist i) p.1 y := by
  have hcw : convertWidth < Klein.width := by norm_num [convertWidth, Klein.width]
  have hz : |z.2.1| < convertWidth :=
    (abs_of_pos h₁).trans_lt (h₂.trans (by norm_num [Seam.rotLo,convertWidth]))
  have he : ∀ᶠ y in 𝓝 z.2, |y.1| < convertWidth :=
    continuousAt_fst.abs.eventually (gt_mem_nhds hz)
  refine regime_germ (eventually_alignment darboux e.smooth_alpha
    (e.twist i) (e.shift i) h₁ (Pants.cuff_invLocalDiffeomorphismAt i (hz.trans hcw)).smoothAt ?_ ?_ ?_)
  · exact he.mono fun _ hy => Pants.area_cuff i (hy.trans hcw)
  · exact he.mono fun _ hy => e.alpha_cuff i (hy.trans hcw)
  · filter_upwards [he, continuousAt_fst.eventually (lt_mem_nhds h₁)] with y hy hp
    exact (pantsStatic_cuff i (hy.trans hcw)).trans
      (converted_cusp (hp.trans_le (le_abs_self _)) hp.ne' hy.le)

private lemma area_kernel (x : Pants) (v : Plane)
    (h : ∀ u, Pants.area x ![v,u] = 0) : v = 0 := by
  obtain ⟨f,z,rfl,-,hf⟩ := darboux x
  have hs : Sends (Pants.area (f z)) (diff f z) := hf.self_of_nhds
  obtain ⟨t,rfl⟩ := hs.surjective v
  have ht (u : Plane) : det t u = 0 := (hs t u).symm.trans (h _)
  have : t = 0 := Prod.ext (by simpa [det] using ht (0,1)) (by simpa [det] using ht (1,0))
  rw [this, map_zero]

lemma metric_isGram {x : Pants} (hx : 0 < x.boundary) : IsGram (metric x) := by
  obtain ⟨e,q,l,n,h⟩ := pantsStatic_rep x
  rw [metric, h, SurfaceCalibration.g_ofFrame]
  refine ⟨complexGram_symm e, fun {v} hv => ?_⟩
  rw [complexGram_self]
  refine pow_pos (norm_pos_iff.mpr fun he => hv (area_kernel x v fun u => ?_)) _
  rw [← pantsStatic_area hx, h, SurfaceCalibration.area_ofFrame, complexArea_im]
  simp [he]

end Yamabe.Surgery.ProductGeometry.Shear

end

end

end OAI
