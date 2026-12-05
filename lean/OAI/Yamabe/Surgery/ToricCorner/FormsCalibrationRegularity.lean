module

public import OAI.Yamabe.Surgery.ToricCorner.FormsExterior
public import OAI.Yamabe.Manifolds.FormWedge
public import OAI.Yamabe.Manifolds.Smooth.Operations
public import OAI.Yamabe.Surgery.CalibrationSmoothForms
public import OAI.Yamabe.Surgery.ToricCorner.FormsCylinderForms
public import OAI.Yamabe.Surgery.ToricCorner.FormsCalibrationIdentities
public import OAI.Yamabe.Surgery.CalibrationFamilies
public import OAI.Yamabe.Manifolds.TorusCharts

namespace OAI

@[expose] public section

noncomputable section
open scoped Matrix
namespace Yamabe.Surgery.ToricCorner.FrameCalculus

open Manifolds
open ProductGeometry Filter Topology
open scoped ContDiff

lemma smoothAt_from {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {x : X}
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) : SmoothAt ⊤ f x :=
  SmoothAt.of_contDiffOn (fun _ hy => ContDiffAt.contDiffWithinAt hy) h

local notation "Z" => Cyl × Cyl
variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

/-- Small DSL for computing exterior derivatives at a point. -/
structure HasExteriorDerivative (a : Form Z U n) (da : Alternating CornerTangent U (n+1))
    (x : Z) : Prop where
  smooth : SmoothFormFamilyAt (fun _ => a) (0 : ℝ) x
  dr_eq : exteriorDerivative a x = da

variable {x : Z}

namespace HasExteriorDerivative
variable {a b : Form Z U n} {da db : Alternating CornerTangent U (n+1)}

lemma conv (ha : HasExteriorDerivative a da x) (h : da = db) : HasExteriorDerivative a db x := h ▸ ha

lemma va1 (ha : HasExteriorDerivative a da x) : (Bundle.forms 1 n).SmoothSectionAt 1 a x :=
  ha.smooth.slice.of_le le_top

lemma add (ha : HasExteriorDerivative a da x) (hb : HasExteriorDerivative b db x) :
    HasExteriorDerivative (fun y => a y + b y) (da + db) x :=
  ⟨ha.smooth.add hb.smooth, by rw [exteriorDerivative_add ha.va1 hb.va1, ha.dr_eq, hb.dr_eq]⟩

lemma map (ha : HasExteriorDerivative a da x) (L : U →L[ℝ] V) :
    HasExteriorDerivative (fun y => Alternating.map L (a y)) (Alternating.map L da) x :=
  ⟨ha.smooth.map smoothAt_const, by rw [exteriorDerivative_map_const ha.va1, ha.dr_eq]⟩

lemma pair {p q : Form Z ℝ n} {dp dq : Alternating CornerTangent ℝ (n+1)}
    (hp : HasExteriorDerivative p dp x) (hq : HasExteriorDerivative q dq x) :
    HasExteriorDerivative (fun y => complexPair (p y) (q y)) (complexPair dp dq) x :=
  (hp.map Complex.ofRealCLM).add
    (hq.map ((ContinuousLinearMap.mul ℝ ℂ Complex.I) ∘L Complex.ofRealCLM))

lemma complexWedge11 {p q : Form Z ℂ 1} {dp dq : Alternating CornerTangent ℂ 2}
    (hp : HasExteriorDerivative p dp x) (hq : HasExteriorDerivative q dq x) :
    HasExteriorDerivative (fun y => p y ⋏ᵢ q y) (dp ⋏ᵢ q x - p x ⋏ᵢ dq) x := by
  refine ⟨hp.smooth.complexWedge hq.smooth, ?_⟩
  unfold complexWedge
  rw [exteriorDerivative_wedge hp.va1 hq.va1, hp.dr_eq, hq.dr_eq, pow_one, neg_one_smul, sub_eq_add_neg]
  rfl

lemma scale (ha : HasExteriorDerivative a da x) {c : Z → ℝ} (hc : SmoothAt ⊤ c x)
    {dc : Alternating CornerTangent ℝ 1} (hdc : Alternating.of1 (diff c x) = dc) :
    HasExteriorDerivative (fun y => c y • a y) ((dc ⋏ᵣ a x).castDegree (add_comm ..) + c x • da) x := by
  refine ⟨ha.smooth.smul (c := fun _ => c) (hc.comp smoothAt_snd), ?_⟩
  rw [exteriorDerivative_smul (hc.of_le le_top) ha.va1, hdc, ha.dr_eq]

lemma mono {p : Form Z U 1} (ha : HasExteriorDerivative p 0 x) {c : Z → ℝ} (hc : SmoothAt ⊤ c x)
    {dc : Alternating CornerTangent ℝ 1} (hdc : Alternating.of1 (diff c x) = dc) :
    HasExteriorDerivative (fun y => c y • p y) (dc ⋏ᵣ p x) x :=
  (ha.scale hc hdc).conv (by rw [smul_zero, add_zero]; rfl)

end HasExteriorDerivative

lemma hasDr_dp₀ (x : Z) : HasExteriorDerivative (fun _ => dp₀) 0 x :=
  ⟨SmoothFormFamilyAt.of_slice (vsm_dp₀ x) _, dr_dp₀ x⟩

lemma hasDr_dp₁ (x : Z) : HasExteriorDerivative (fun _ => dp₁) 0 x :=
  ⟨SmoothFormFamilyAt.of_slice (vsm_dp₁ x) _, dr_dp₁ x⟩

lemma hasDr_dt₀ (x : Z) : HasExteriorDerivative (fun _ => dt₀) 0 x :=
  ⟨SmoothFormFamilyAt.of_slice (vsm_dt₀ x) _, dr_dt₀ x⟩

lemma hasDr_dt₁ (x : Z) : HasExteriorDerivative (fun _ => dt₁) 0 x :=
  ⟨SmoothFormFamilyAt.of_slice (vsm_dt₁ x) _, dr_dt₁ x⟩

lemma hasDr_alpha (x : Z) :
    HasExteriorDerivative (fun y => alpha (momentum y)) (dp₀ ⋏ᵣ dt₀ + dp₁ ⋏ᵣ dt₁) x := by
  refine ((hasDr_dt₀ x).mono ((smooth_momentum x).apply 0) ?_).add
    ((hasDr_dt₁ x).mono ((smooth_momentum x).apply 1) ?_)
  all_goals
    ext1 v
    change diff (fun y => momentum y _) x (v 0) = _
    rw [diff_pi_apply ((smooth_momentum x).of_le le_top), ContinuousLinearMap.comp_apply, diff_momentum]
    rfl

lemma diff_scalar {s : Vec → ℝ} (hs : SmoothAt ⊤ s (momentum x)) :
    Alternating.of1 (diff (fun y => s (momentum y)) x) = pform (grad2 s (momentum x)) := by
  ext1 v
  change diff (s ∘ momentum) x (v 0) = _
  rw [diff_comp (hs.of_le le_top) ((smooth_momentum x).of_le le_top), ContinuousLinearMap.comp_apply,
    diff_selfModel s, diff_momentum, fderiv_eq_dot_grad2, pform_v, dotProduct_comm]

variable {f : Vec → MetricCoefficients}

lemma hasDr_row (hf : SmoothAt ⊤ f (momentum x)) (i : Fin 2) :
    HasExteriorDerivative (fun y => pform ((f (momentum y)).1 i))
      (curlVec f (momentum x) i • (dp₀ ⋏ᵣ dp₁)) x := by
  have h₀ := (hf.fst.apply i).apply 0
  have h₁ := (hf.fst.apply i).apply 1
  refine (((hasDr_dp₀ x).mono (h₀.comp (smooth_momentum x)) (diff_scalar h₀)).add
    ((hasDr_dp₁ x).mono (h₁.comp (smooth_momentum x)) (diff_scalar h₁))).conv ?_
  unfold pform curlVec
  blade

lemma hasDr_zz (hf : SmoothAt ⊤ f (momentum x)) :
    HasExteriorDerivative (fun y => (f (momentum y)).z0 ⋏ᵢ (f (momentum y)).z1)
      ((dp₀ ⋏ᵣ dp₁) ⋏ᵣ (curlVec f (momentum x) 0 • (f (momentum x)).z1 -
                         curlVec f (momentum x) 1 • (f (momentum x)).z0)) x := by
  refine (((hasDr_row hf 0).pair (hasDr_dt₀ x)).complexWedge11
    ((hasDr_row hf 1).pair (hasDr_dt₁ x))).conv ?_
  rw [← MetricCoefficients.z1, ← MetricCoefficients.z0]
  blade

end Yamabe.Surgery.ToricCorner.FrameCalculus

end
end
end OAI

namespace OAI

@[expose] public section

noncomputable section
open scoped Matrix
namespace Yamabe.Surgery.ToricCorner.FrameCalculus

open Manifolds
open ProductGeometry Filter Topology
open scoped ContDiff
local notation "Z" => Cyl × Cyl

/-- Local assumptions in momentum coordinates. -/
structure RegularCoefficients (f : Vec → MetricCoefficients) (x : Z) : Prop where
  smooth : SmoothAt ⊤ f (momentum x)
  near : ∀ᶠ p in 𝓝 (momentum x), (f p).IsPositive

def factor (d : MetricCoefficients) : ℝ := Real.exp (d.2 - d.logWeight)

lemma factor_eq {d : MetricCoefficients} (hg : d.IsPositive) :
    factor d = (Real.sqrt d.matrix.det)⁻¹ := by
  rw [factor, MetricCoefficients.logWeight, ← Real.log_sqrt hg.det_pos.le, sub_add_cancel_left,
    Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr hg.det_pos)]

lemma diff_factor {u s : Vec → ℝ} {x : Z} (hu : SmoothAt ⊤ u (momentum x))
    (hs : SmoothAt ⊤ s (momentum x)) :
    Alternating.of1 (diff (fun y => Real.exp (u (momentum y) - s (momentum y))) x) =
      Real.exp (u (momentum x) - s (momentum x)) •
        (pform (grad2 u (momentum x)) - pform (grad2 s (momentum x))) := by
  have he : SmoothAt ⊤ Real.exp (u (momentum x) - s (momentum x)) :=
    SmoothAt.of_contDiff Real.contDiff_exp
  rw [diff_scalar (s := fun p => Real.exp (u p - s p)) (he.comp_of_eq (hu.sub hs) rfl)]
  have du := hu.contDiffAt.differentiableAt (by simp)
  have ds := hs.contDiffAt.differentiableAt (by simp)
  ext1 v
  change pform _ v = _ * (pform _ v - pform _ v)
  have hv (g : Vec → ℝ) :
      pform (grad2 g (momentum x)) v = fderiv ℝ g (momentum x) (momentumComponent (v 0)) := by
    rw [pform_v, dotProduct_comm, ← fderiv_eq_dot_grad2]
  rw [hv, hv, hv]
  exact DFunLike.congr_fun ((du.hasFDerivAt.sub ds.hasFDerivAt).exp.fderiv) (momentumComponent (v 0))

namespace RegularCoefficients
variable {f : Vec → MetricCoefficients} {x : Z}

lemma good (h : RegularCoefficients f x) : (f (momentum x)).IsPositive := h.near.self_of_nhds

lemma smoothAt_log (h : RegularCoefficients f x) : SmoothAt ⊤ (fun p => (f p).logWeight)
    (momentum x) := by
  apply smoothAt_from
  filter_upwards [h.smooth.eventually, h.near] with p hp hg
  exact hg.logWeight_contDiffAt.comp p hp.contDiffAt

lemma smoothAt_factor (h : RegularCoefficients f x) : SmoothAt ⊤
    (fun y => factor (f (momentum y))) x :=
  ((smooth_iff.mpr Real.contDiff_exp).comp_smoothAt (h.smooth.snd.sub h.smoothAt_log)).comp (smooth_momentum x)

lemma log_l (h : RegularCoefficients f x) :
    (signedCalibration f (momentum x)).logDerivative =
    Alternating.of1 (diff (fun y => Real.log (signedCalibration f (momentum y)).weight) x) := by
  simp only [signedCalibration_q, MetricCoefficients.weight, Real.log_exp]
  exact (diff_scalar h.smoothAt_log).symm

lemma dr_beta (h : RegularCoefficients f x) :
    exteriorDerivative (fun y => (f (momentum y)).firstForm ⋏ᵢ (f (momentum y)).secondForm) x =
    (pform (grad2 (fun p => (f p).2) (momentum x)) - pform (slopeVec f (momentum x))) ⋏ᵣ
      ((f (momentum x)).firstForm ⋏ᵢ (f (momentum x)).secondForm)
    + (f (momentum x)).curlPiece (curlVec f (momentum x)) := by
  have hc : (fun y => (f (momentum y)).firstForm ⋏ᵢ (f (momentum y)).secondForm) =ᶠ[𝓝 x]
      (fun y => factor (f (momentum y)) • ((f (momentum y)).z0 ⋏ᵢ (f (momentum y)).z1)) := by
    filter_upwards [continuous_momentum.continuousAt.eventually h.near] with y hy
    rw [frame_beta hy, factor_eq hy]
  have hd : Alternating.of1 (diff (fun y => factor (f (momentum y))) x) =
      factor (f (momentum x)) • (pform (grad2 (fun p => (f p).2) (momentum x)) - pform (slopeVec f (momentum x))) :=
    diff_factor h.smooth.snd h.smoothAt_log
  rw [exteriorDerivative_congr hc, ((hasDr_zz h.smooth).scale h.smoothAt_factor hd).dr_eq,
    factor_eq h.good, Alternating.scalarWedge_smul_left, frame_beta h.good, Alternating.scalarWedge_smul_right]
  rfl

lemma alpha_beta (d : MetricCoefficients) (p : Vec) (hg : d.IsPositive) :
    Complex.I • (alpha p ⋏ᵣ (d.firstForm ⋏ᵢ d.secondForm)) =
    -(pform (d.matrix *ᵥ p) ⋏ᵣ (d.firstForm ⋏ᵢ d.secondForm)) := by
  rw [← complexWedge_complex_left, ← complexWedge_smul_left, ← complexWedge_complex_left]
  rw [← add_eq_zero_iff_eq_neg, add_comm (_ ⋏ᵢ _), ← complexWedge_add_left, connection_piece hg,
    z0_frame hg, z1_frame hg]
  blade

lemma torsion (h : RegularCoefficients f x) :
    SignedCalibration.weightedTorsion (fun y => (f (momentum y)).firstForm) (fun y => (f (momentum y)).secondForm)
      (fun y => alpha (momentum y)) (pform (slopeVec f (momentum x))) x =
    (f (momentum x)).nPiece (defectVec f (momentum x)) (curlVec f (momentum x)) := by
  simp only [SignedCalibration.weightedTorsion]
  rw [h.dr_beta, alpha_beta _ _ h.good, MetricCoefficients.nPiece, defectVec,
    pform_sub, Alternating.scalarWedge_sub_left, Alternating.scalarWedge_sub_left]
  abel

lemma law (h : RegularCoefficients f x) :
    SignedCalibration.FrameIdentities
      (fun y => signedCalibration f (momentum y))
      (fun y => (f (momentum y)).firstForm)
      (fun y => (f (momentum y)).secondForm)
      (fun y => alpha (momentum y))
      x where
  weight_pos := (f (momentum x)).weight_pos
  logDerivative := h.log_l
  curvature := by
    rw [(hasDr_alpha x).dr_eq, signedCalibration_area h.good, productArea, Cyl.area, Alternating.pull_scalarWedge, Alternating.pull_scalarWedge]
    rfl
  frame := by
    conv_lhs =>
      rw [signedCalibration]
      rw [← h.torsion]
    rfl

end RegularCoefficients
end Yamabe.Surgery.ToricCorner.FrameCalculus

end
end
end OAI

namespace OAI

public section

open scoped Matrix
namespace Yamabe.Surgery.ToricCorner

open FrameCalculus

open Manifolds ProductGeometry Filter Topology
open scoped ContDiff

theorem signedCalibration_shows {f : ℝ → Vec → MetricCoefficients} {r : ℝ} {x : Cyl × Cyl}
    (hf : ∀ᶠ z in 𝓝 (r, momentum x), ContDiffAt ℝ ∞ (Function.uncurry f) z)
    (hg : ∀ᶠ z in 𝓝 (r, momentum x), (f z.1 z.2).IsPositive) :
    SignedCalibration.LocalFrame
      (fun t y => signedCalibration (f t) (momentum y))
      (fun t y => (f t (momentum y)).firstForm)
      (fun t y => (f t (momentum y)).secondForm)
      (fun _ y => alpha (momentum y))
      r x := by
  have hs : SmoothAt ⊤ (Function.uncurry f) (r, momentum x) := smoothAt_from hf
  have momFam : SmoothAt ⊤ (fun z : ℝ × (Cyl × Cyl) => (z.1,momentum z.2)) (r,x) :=
    smoothAt_fst.prodMk (smooth_momentum.comp_smoothAt smoothAt_snd)
  have coeff (c : MetricCoefficients → ℝ) (hc : ∀ d : MetricCoefficients, d.IsPositive → ContDiffAt ℝ ∞ c d) :
      SmoothAt ⊤ (fun z : ℝ × (Cyl × Cyl) => c (f z.1 (momentum z.2))) (r,x) := by
    have hh : SmoothAt ⊤ (c ∘ Function.uncurry f) (r, momentum x) := by
      apply smoothAt_from
      filter_upwards [hf,hg] with z hz hd
      exact (hc _ hd).comp z hz
    exact hh.comp_of_eq momFam rfl
  have hsC := coeff MetricCoefficients.shearCoefficient (fun _ h => h.c_contDiffAt)
  constructor
  · exact coeff MetricCoefficients.weight (fun _ h => h.weight_contDiffAt)
  · have hsL := coeff MetricCoefficients.firstScale (fun _ h => h.l_contDiffAt)
    unfold MetricCoefficients.firstForm
    apply SmoothFormFamilyAt.complexPair
    · exact SmoothFormFamilyAt.smul hsL (SmoothFormFamilyAt.of_slice (vsm_dp₀ x) r)
    · apply SmoothFormFamilyAt.smul
      · exact hsL.inv hg.self_of_nhds.l_pos.ne'
      · exact (SmoothFormFamilyAt.of_slice (vsm_dt₀ x) r).sub (SmoothFormFamilyAt.smul hsC (SmoothFormFamilyAt.of_slice (vsm_dt₁ x) r))
  · have hsM := coeff MetricCoefficients.secondScale (fun _ h => h.m_contDiffAt)
    unfold MetricCoefficients.secondForm
    apply SmoothFormFamilyAt.complexPair
    · apply SmoothFormFamilyAt.smul
      · exact hsM
      · exact (SmoothFormFamilyAt.of_slice (vsm_dp₁ x) r).add (SmoothFormFamilyAt.smul hsC (SmoothFormFamilyAt.of_slice (vsm_dp₀ x) r))
    · exact SmoothFormFamilyAt.smul (hsM.inv hg.self_of_nhds.m_pos.ne') (SmoothFormFamilyAt.of_slice (vsm_dt₁ x) r)
  · exact SmoothFormFamilyAt.of_slice (hasDr_alpha x).smooth.slice r
  · filter_upwards [momFam.continuousAt.eventually hs.eventually,
      momFam.continuousAt.eventually hg.eventually_nhds] with z hz hg'
    have ht : SmoothAt ⊤ (fun p => (z.1,p)) (momentum z.2) := smoothAt_const.prodMk smoothAt_id
    apply RegularCoefficients.law
    exact ⟨hz.comp ht, ht.continuousAt.eventually hg'⟩

theorem signedCalibration_law {f : Vec → MetricCoefficients} {x : Cyl × Cyl}
    (hf : ∀ᶠ z in 𝓝 (momentum x), ContDiffAt ℝ ∞ f z)
    (hg : ∀ᶠ z in 𝓝 (momentum x), (f z).IsPositive) :
    SignedCalibration.FrameIdentities
      (fun y => signedCalibration f (momentum y))
      (fun y => (f (momentum y)).firstForm)
      (fun y => (f (momentum y)).secondForm)
      (fun y => alpha (momentum y))
      x :=
  RegularCoefficients.law ⟨smoothAt_from hf,hg⟩

end Yamabe.Surgery.ToricCorner

end
end OAI
