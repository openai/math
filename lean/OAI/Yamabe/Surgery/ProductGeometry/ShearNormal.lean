module

public import OAI.Yamabe.Surgery.ProductGeometry.ShearedCoframe
import OAI.Yamabe.Surgery.CoframeWedgeCalculus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceCollar
import OAI.Yamabe.Manifolds.FormWedge
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace OAI

/-!
# Normal factor weighted-torsion identity
-/

noncomputable section

namespace Yamabe.Surgery.ProductGeometry.Shear
open Manifolds Filter Topology
open scoped Yamabe.NormedInstances ContDiff
set_option maxSynthPendingDepth 8

variable {s : ℝ}
open ToricCorner.ExceptionalProfile

public lemma size_pos (hs : 0 < s) (p : ℝ) : 0 < size s p :=
  Real.sqrt_pos.2 (U_pos hs p)

private lemma smoothU (s : ℝ) : ContDiff ℝ ∞ (U s) := by
  unfold U
  exact (j_contDiff.comp (by fun_prop)).div_const _

public lemma smooth_size (hs : 0 < s) : ContDiff ℝ ∞ (size s) :=
  (smoothU s).sqrt fun p => (U_pos hs p).ne'

public lemma smooth_size_inv (hs : 0 < s) : ContDiff ℝ ∞ (fun p => (size s p)⁻¹) :=
  (smooth_size hs).inv fun p => (size_pos hs p).ne'

private lemma deriv_inv (hs : 0 < s) (p : ℝ) :
    deriv (fun r => (size s r)⁻¹) p =
      p * size s p - Profile.logSlope (U s) p * (size s p)⁻¹ := by
  have hd := ((smoothU s).differentiable (by simp) p).hasDerivAt
  have hp := U_pos hs p
  have hb := Real.sqrt_pos.2 hp
  unfold size Profile.logSlope
  refine (((hd.sqrt hp.ne').inv hb.ne').deriv).trans ?_
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Plane]
variable {a : X → UnitAddCircle} {f : ℝ → ℝ} {z : Collar X}

/-- The potential is the pin's tilted potential plus a gap term. -/
private lemma split :
    potential a f z =
      z.1.1 • δ a f z + (f z.1.1 - z.1.1 * deriv f z.1.1) • dA a z := by
  rw [potential, δ, sub_smul, smul_add, smul_smul]
  abel

public lemma torsion_of_de (hs : 0 < s)
    (h : exteriorDerivative (frame a s f) z = complexPair 0 (
      (deriv (fun r => (size s r)⁻¹) z.1.1 • dp) ⋏ᵣ δ a f z +
      (size s z.1.1)⁻¹ • ((deriv (deriv f) z.1.1 • dp) ⋏ᵣ dA a z))) :
    torsion a s f z =
      SurfaceCalibration.weightedTorsion (frame a s f) (potential a f) (normal a s f z).logDerivative z := by
  have hb := size_pos hs z.1.1
  have hu : U s z.1.1 = size s z.1.1 ^ 2 := (Real.sq_sqrt (U_pos hs _).le).symm
  rw [SurfaceCalibration.weightedTorsion, h, l_normal_eq, split, deriv_inv hs]
  dsimp only [torsion]
  rw [frame_eq, hu]
  blade_coeffs <;> field_simp <;> ring

end Yamabe.Surgery.ProductGeometry.Shear

end
end OAI

namespace OAI

/-!
# The normal factor satisfies the smooth recipe law
-/

noncomputable section

namespace Yamabe.Surgery.ProductGeometry.Shear
open Manifolds Filter Topology
open scoped Yamabe.NormedInstances ContDiff
set_option maxSynthPendingDepth 8

section

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Exterior derivative bundled with smoothness. -/
private def HasD (α : Form X V 1) (x : X) (a : Alternating E V 2) : Prop :=
  (Bundle.forms 1 1).SmoothSectionAt ⊤ α x ∧ exteriorDerivative α x = a

namespace HasD

variable [RegularModel X ⊤]
variable {α β : Form X V 1} {x : X} {a b : Alternating E V 2}

private lemma add (ha : HasD α x a) (hb : HasD β x b) :
    HasD (fun y => α y + β y) x (a+b) :=
  ⟨ha.1.add hb.1, by rw [exteriorDerivative_add (ha.1.of_le le_top) (hb.1.of_le le_top), ha.2, hb.2]⟩

private lemma map (L : V →L[ℝ] W) (ha : HasD α x a) :
    HasD (fun y => Alternating.map L (α y)) x (Alternating.map L a) :=
  ⟨Bundle.SmoothSectionWithin.alternatingTensors_map_one ha.1 smoothWithin_const, by rw [exteriorDerivative_map_const (ha.1.of_le le_top), ha.2]⟩

private lemma pair {η μ : Form X ℝ 1} {r s : Alternating E ℝ 2}
    (h : HasD η x r) (k : HasD μ x s) :
    HasD (fun y => complexPair (η y) (μ y)) x (complexPair r s) :=
  (h.map Complex.ofRealCLM).add (k.map (Complex.I • Complex.ofRealCLM))

private lemma smul {c : X → ℝ} (ha : HasD α x a) (hc : SmoothAt ⊤ c x) :
    HasD (fun y => c y • α y) x (Alternating.of1 (diff c x) ⋏ᵣ α x + c x • a) := by
  refine ⟨ha.1.smul hc, ?_⟩
  rw [exteriorDerivative_smul (hc.of_le le_top) (ha.1.of_le le_top), ha.2]
  rfl

variable {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [RegularModel Y ⊤]

private lemma pull {f : Y → X} {y : Y} (ha : HasD α (f y) 0) (hf : SmoothAt ⊤ f y) :
    HasD (fun z => (α (f z)).pull (diff f z)) y 0 := by
  refine ⟨ha.1.pullForm_one hf, ?_⟩
  refine (exteriorDerivative_pullForm (ha.1.of_le le_top) (hf.of_le le_top)).trans ?_
  change (exteriorDerivative α (f y)).pull (diff f y) = 0
  rw [ha.2, Alternating.pull_zero]

end HasD

end

variable {X : Type} [TopologicalSpace X] [Space X] [Model X Plane] [RegularModel X ⊤]
variable {a : X → UnitAddCircle} {s : ℝ} {f : ℝ → ℝ} {z : Collar X}

/-- Scaling by a function of the momentum. -/
private lemma HasD.radial {α : Form (Collar X) ℝ 1} {b : Alternating Four ℝ 2}
    (h : HasD α z b) (hf : ContDiff ℝ ∞ f) :
    HasD (fun y => f y.1.1 • α y) z
      ((deriv f z.1.1 • dp) ⋏ᵣ α z + f z.1.1 • b) := by
  have hs : SmoothAt ⊤ (f ∘ momentum) z := (SmoothAt.of_contDiff hf).comp smoothAt_momentum
  have hd : Alternating.of1 (diff (f ∘ momentum) z) = deriv f z.1.1 • dp := by
    ext v
    exact diff_profile (SmoothAt.of_contDiff hf) (v 0)
  rw [← hd]; exact h.smul hs

private lemma hasD_cyldt (z : Cyl) : HasD (fun _ => Cyl.dt) z 0 :=
  ⟨Cyl.vsm_dt z, Cyl.dr_dt z⟩

private lemma hasD_dp (z : Collar X) : HasD (fun _ => dp) z 0 := by
  have h : HasD (fun _ => Cyl.dp) z.1 0 := ⟨Cyl.vsm_dp _, Cyl.dr_dp _⟩
  simpa only [diff_prod1, dp] using h.pull (y := z) smoothAt_fst

private lemma hasD_dt (z : Collar X) : HasD (fun _ => dt) z 0 := by
  simpa only [diff_prod1, dt] using (hasD_cyldt _).pull (y := z) smoothAt_fst

private lemma hasD_dA (ha : Smooth ⊤ a) (z : Collar X) : HasD (dA a) z 0 := by
  let g : Collar X → Cyl := fun y => (0, a y.2)
  have hs : Smooth ⊤ g := fun _ => smoothAt_const.prodMk ((ha _).comp smoothAt_snd)
  have e : dA a = fun y => Cyl.dt.pull (diff g y) := by
    funext y
    change _ = Cyl.dt.pull (diff (fun z => (0,(a ∘ Prod.snd) z)) y)
    have h1 : SmoothAt 1 a y.2 := (ha _).of_le le_top
    rw [diff_prodMk smoothAt_const (h1.comp smoothAt_snd), diff_comp h1 smoothAt_snd, diff_prod2]
    rfl
  rw [e]; exact (hasD_cyldt _).pull (hs z)

private lemma hasD_delta (ha : Smooth ⊤ a) (hf : ContDiff ℝ ∞ f) (z : Collar X) :
    HasD (δ a f) z ((deriv (deriv f) z.1.1 • dp) ⋏ᵣ dA a z) := by
  have hd := (contDiff_infty_iff_deriv.mp hf).2
  unfold δ
  simpa only [smul_zero, add_zero, zero_add] using
    (hasD_dt z).add ((hasD_dA ha z).radial hd)

private lemma hasD_potential (ha : Smooth ⊤ a) (hf : ContDiff ℝ ∞ f) (z : Collar X) :
    HasD (potential a f) z (dp ⋏ᵣ δ a f z) := by
  have h := ((hasD_dt z).radial contDiff_id).add ((hasD_dA ha z).radial hf)
  simp only [deriv_id, one_smul, smul_zero, add_zero] at h
  have he : dp ⋏ᵣ δ a f z =
      dp ⋏ᵣ dt + (deriv f z.1.1 • dp) ⋏ᵣ dA a z := by
    rw [δ, Alternating.scalarWedge_add_right, Alternating.scalarWedge_smul_right, Alternating.scalarWedge_smul_left]
  rw [he]
  exact h

private lemma regular_frame (ha : Smooth ⊤ a) (hf : ContDiff ℝ ∞ f)
    (hs : 0 < s) (z : Collar X) :
    (Bundle.forms 1 1).SmoothSectionAt ⊤ (frame a s f) z ∧
      torsion a s f z =
        SurfaceCalibration.weightedTorsion (frame a s f) (potential a f) (normal a s f z).logDerivative z := by
  have hp := (hasD_dp z).radial (smooth_size hs)
  rw [smul_zero, add_zero, Alternating.scalarWedge_smul_left, Alternating.scalarWedge_self_odd _ odd_one, smul_zero] at hp
  have h := hp.pair ((hasD_delta ha hf z).radial (smooth_size_inv hs))
  rw [← funext (frame_eq a s f)] at h
  exact ⟨h.1, torsion_of_de hs h.2⟩

private lemma law (ha : Smooth ⊤ a) (hf : ContDiff ℝ ∞ f)
    (hs : 0 < s) (z : Collar X) :
    SurfaceCalibration.FrameIdentities (normal a s f) (frame a s f) (potential a f) z := by
  have h := pinchedCollar_shows (x := z.1) hs (0 : ℝ)
  have pinLaw := h.laws.self_of_nhds
  constructor
  · exact pinLaw.weight_pos
  · let q (y : Cyl) := (pinchedCollar s y.1).weight
    have hq : SmoothAt ⊤ q z.1 := h.smoothWeight.comp (smoothAt_const.prodMk smoothAt_id)
    have hl : SmoothAt 1 Real.log (q z.1) :=
      SmoothAt.of_contDiffAt (Real.contDiffAt_log.mpr pinLaw.weight_pos.ne') (by simp)
    have hf : (normal a s f z).logDerivative =
        (pinchedCollar s z.1.1).logDerivative.pull (ContinuousLinearMap.fst ℝ Plane Plane) := by
      rw [l_normal_eq, pinchedCollar, profile, SurfaceCalibration.l_ofFrame, Alternating.pull_smul]
      rfl
    change _ = Alternating.of1 (diff ((Real.log ∘ q) ∘ Prod.fst) z)
    rw [hf, diff_comp (hl.comp (hq.of_le le_top)) smoothAt_fst, diff_prod1]
    exact congrArg (Alternating.pull _) pinLaw.logDerivative
  · rw [area_normal_eq _ _ _ _ (pinchedCollar_area hs)]
    exact (hasD_potential ha hf z).2
  · rw [← (regular_frame ha hf hs z).2]
    rfl

public lemma shows_normal (ha : Smooth ⊤ a) (hf : ContDiff ℝ ∞ f)
    (hs : 0 < s) (r : ℝ) (z : Collar X) :
    SurfaceCalibration.LocalFrame (fun _ => normal a s f) (fun _ => frame a s f)
      (fun _ => potential a f) r z where
  smoothWeight := (pinchedCollar_shows (x := z.1) hs r).smoothWeight.comp_of_eq
    (x := (r,z)) (smoothAt_fst.prodMk smoothAt_snd.fst) rfl
  smoothFirst := (regular_frame ha hf hs z).1.pull (p := Prod.snd) (y := (r,z)) smoothAt_snd
  smoothConnection := (hasD_potential ha hf z).1.pull (p := Prod.snd) (y := (r,z)) smoothAt_snd
  laws := Eventually.of_forall fun _ => law ha hf hs _

end Yamabe.Surgery.ProductGeometry.Shear

end

end OAI
