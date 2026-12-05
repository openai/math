module

public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceProfile
import OAI.Yamabe.Manifolds.Alternating.ScalarWedge
import OAI.Yamabe.Manifolds.Gram.Basic
import OAI.Yamabe.Surgery.CoframeLineIdentities
public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceCylinderForms
import OAI.Yamabe.Manifolds.Smooth.Operations
import OAI.Yamabe.Surgery.CoframeWedgeCalculus
import OAI.Yamabe.Manifolds.ProductModel

namespace OAI

/-!
Pointwise recipe calculations. Work also at bad/degenerate points to
make symmetry and overlap unconditional.
-/

set_option autoImplicit false

public section
noncomputable section
namespace Yamabe.Surgery.ProductGeometry.SurfaceCoframes
open Manifolds

local notation "B" => ℝ × ℝ

theorem area_all (v : Fin 2 → B) :
    Cyl.area v = (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1 := by
  rw [Cyl.area, Alternating.scalarWedge_one_one]
  simp [Cyl.dp, Cyl.dt, mul_comm]

theorem area_apply (v w : B) : Cyl.area ![v,w] = v.1 * w.2 - v.2 * w.1 :=
  area_all _

@[expose] def std (a d q b : ℝ) : SurfaceCalibration (B) :=
  SurfaceCalibration.ofFrame (complexPair (a • Cyl.dp) (d • Cyl.dt)) q (b • Cyl.dp) 0

section
variable {a d q b : ℝ}

theorem flat : (std a d q b).Flat := by simp [std]
theorem rep : (std a d q b).Representable := SurfaceCalibration.rep_ofFrame ..

theorem g (v w : B) :
    (std a d q b).metric v w = a^2 * v.1 * w.1 + d^2 * v.2 * w.2 := by
  simp [std, complexGram_apply, Cyl.dp, Cyl.dt]
  ring

theorem area : (std a d q b).area = (a*d) • Cyl.area := by
  simp [std, SurfaceCalibration.ofFrame, complexArea, Cyl.area, smul_smul, mul_comm]

theorem orient {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {L : (B) →L[ℝ] (B)} (hL : ∀ v, L v = (s*v.1, s*(σ • v.2))) :
    SurfaceCalibration.pull L (std a d q (s*b)) = SurfaceCalibration.signed σ (std a d q b) := by
  apply SurfaceCalibration.Flat.ext (flat.pull _) (flat.signed _) (rep.pull _) (rep.signed _)
  · refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    rcases hs with rfl | rfl <;> rcases hσ with rfl | rfl <;>
      simp [g, Gram.pull_apply, hL]
  · simp [std]
  · ext v
    rcases hs with rfl | rfl <;> simp [std, Cyl.dp, hL]
  · ext v
    rcases hs with rfl | rfl <;> rcases hσ with rfl | rfl <;>
      simp [SurfaceCalibration.signed, area, area_all, hL] <;> ring

end

variable {U V : ℝ → ℝ} {p c s : ℝ}

theorem profile_std :
    profile U V p = std (Real.sqrt (U p)) (Real.sqrt (U p))⁻¹
      (Profile.q U V p) (Profile.logSlope U p) := rfl

theorem profile_flat : (profile U V p).Flat := flat
theorem profile_rep : (profile U V p).Representable := rep

theorem profile_g (h : 0 < U p) (v w : B) :
    (profile U V p).metric v w = U p * v.1 * w.1 + (U p)⁻¹ * v.2 * w.2 := by
  rw [profile_std, g, inv_pow, Real.sq_sqrt h.le]

theorem profile_area (h : 0 < U p) :
    (profile U V p).area = Cyl.area := by
  rw [profile_std, area, mul_inv_cancel₀ (Real.sqrt_pos.mpr h).ne', one_smul]

theorem profile_l_bound {K : ℝ} (h : 0 < U p)
    (hs : |Profile.logSlope U p| ≤ K * Real.sqrt (U p)) :
    UnitBallBound (profile U V p).metric K (profile U V p).logDerivative := by
  intro v hv
  rw [Real.norm_eq_abs]
  exact l_bound_model h hs (v 0) ((profile_g h _ _).symm.le.trans (hv 0))

theorem profile_symm (hU : ∀ p, U (-p) = U p) (hV : ∀ p, V (-p) = V p) (p : ℝ)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {L : (B) →L[ℝ] (B)}
    (hL : ∀ v, L v = (-v.1, -(σ • v.2))) :
    SurfaceCalibration.pull L (profile U V (-p)) = SurfaceCalibration.signed σ (profile U V p) := by
  rw [profile_std, profile_std, Profile.q, hU, hV, logSlope_neg hU, ← neg_one_mul]
  exact orient hσ (Or.inr rfl) (by simpa using hL)

theorem profile_turn (p : ℝ)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {L : (B) →L[ℝ] (B)}
    (hL : ∀ v, L v = (v.1, σ • v.2)) :
    SurfaceCalibration.pull L (profile U V p) = SurfaceCalibration.signed σ (profile U V p) := by
  rw [profile_std, ← orient hσ (Or.inl rfl) (L := L) (by simpa using hL), one_mul]

theorem hyper_std : hyper c p = std (hyperH c p)⁻¹ (hyperH c p) 1 0 := by
  rw [hyper, std, zero_smul]

theorem hyper_flat : (hyper c p).Flat := by rw [hyper_std]; exact flat
theorem hyper_rep : (hyper c p).Representable := by rw [hyper_std]; exact rep

theorem hyper_g (h : 0 < p^2 + c^2) (v w : B) :
    (hyper c p).metric v w = (p^2+c^2)⁻¹ * v.1 * w.1 + (p^2+c^2) * v.2 * w.2 := by
  rw [hyper_std, g, inv_pow, hyperH, Real.sq_sqrt h.le]

theorem hyper_area (h : 0 < p^2 + c^2) : (hyper c p).area = Cyl.area := by
  rw [hyper_std, area, hyperH, inv_mul_cancel₀ (Real.sqrt_pos.mpr h).ne', one_smul]

theorem hyper_symm (p : ℝ)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {L : (B) →L[ℝ] (B)}
    (hL : ∀ v, L v = (-v.1, -(σ • v.2))) :
    SurfaceCalibration.pull L (hyper c (-p)) = SurfaceCalibration.signed σ (hyper c p) := by
  rw [hyper_std, hyper_std, ← orient hσ (Or.inr rfl) (L := L) (by simpa using hL)]
  simp [hyperH]

theorem hyper_turn (p : ℝ)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {L : (B) →L[ℝ] (B)}
    (hL : ∀ v, L v = (v.1, σ • v.2)) :
    SurfaceCalibration.pull L (hyper c p) = SurfaceCalibration.signed σ (hyper c p) := by
  rw [hyper_std, ← orient hσ (Or.inl rfl) (L := L) (by simpa using hL), one_mul]

theorem cusp_dp (hp : 0 < p) : UnitBallBound (cusp p).metric p Cyl.dp := by
  intro v hv
  specialize hv 0
  rw [cusp, hyper_g (by positivity), show p^2 + (0:ℝ)^2 = p^2 by ring] at hv
  have h := l_bound_model (u := (p^2)⁻¹) (b := 1) (K := p) (by positivity)
    (by rw [Real.sqrt_inv, Real.sqrt_sq hp.le, mul_inv_cancel₀ hp.ne', abs_one])
    (v 0) (by rwa [inv_inv])
  rw [one_mul] at h
  rw [Real.norm_eq_abs]
  exact h

theorem pinchedCollar_flat : (pinchedCollar s p).Flat := profile_flat
theorem pinchedCollar_rep : (pinchedCollar s p).Representable := profile_rep

theorem pinchedCollar_g (hs : 0 < s) (v w : B) :
    (pinchedCollar s p).metric v w = ToricCorner.ExceptionalProfile.U s p * v.1 * w.1 + (ToricCorner.ExceptionalProfile.U s p)⁻¹ * v.2 * w.2 :=
  profile_g (ToricCorner.ExceptionalProfile.U_pos hs p) v w

theorem pinchedCollar_area (hs : 0 < s) : (pinchedCollar s p).area = Cyl.area :=
  profile_area (ToricCorner.ExceptionalProfile.U_pos hs p)

theorem pinchedCollar_symm (p : ℝ)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {L : (B) →L[ℝ] (B)}
    (hL : ∀ v, L v = (-v.1, -(σ • v.2))) :
    SurfaceCalibration.pull L (pinchedCollar s (-p)) = SurfaceCalibration.signed σ (pinchedCollar s p) :=
  profile_symm (ToricCorner.ExceptionalProfile.U_neg s) (ToricCorner.ExceptionalProfile.V_neg s) p hσ hL

theorem pinchedCollar_turn (p : ℝ)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {L : (B) →L[ℝ] (B)}
    (hL : ∀ v, L v = (v.1, σ • v.2)) :
    SurfaceCalibration.pull L (pinchedCollar s p) = SurfaceCalibration.signed σ (pinchedCollar s p) :=
  profile_turn p hσ hL

theorem pinchedCollar_bounds : ∃ K : ℝ, 1 ≤ K ∧ ∀ s, 0 < s → ∀ p,
    let a := pinchedCollar s p
    K⁻¹ ≤ a.weight ∧ a.weight ≤ K ∧ UnitBallBound a.metric K a.logDerivative ∧
      (s ≤ 1 → |p| ≤ 1 → ∀ v, p^2 * a.metric v v ≤ K * ‖v‖^2) := by
  obtain ⟨C,hC,w⟩ := ToricCorner.ExceptionalProfile.weight_bounds
  obtain ⟨D,hD,h⟩ := pinchedCollar_slope_bound
  let K := max (max C D) 1602
  have cK : C ≤ K := le_max_of_le_left (le_max_left _ _)
  have dK : D ≤ K := le_max_of_le_left (le_max_right _ _)
  refine ⟨K,hC.trans cK,?_⟩
  intro s hs p
  dsimp only
  rw [pinchedCollar_q hs]
  refine ⟨(inv_anti₀ (zero_lt_one.trans_le hC) cK).trans (w _).1,(w _).2.trans cK,?_,?_⟩
  · exact profile_l_bound (ToricCorner.ExceptionalProfile.U_pos hs p)
      ((h _ _ hs).trans (mul_le_mul_of_nonneg_right dK (Real.sqrt_nonneg _)))
  · intro hs' hp v
    rw [pinchedCollar_g hs]
    exact (pinchedCollar_metric_bound hs hs' hp v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end Yamabe.Surgery.ProductGeometry.SurfaceCoframes

end
end
end OAI

namespace OAI

/-!
Local coframe calculation. With frame
`e = √U dp + i (√U)⁻¹ dt` and connection `α = p dt`, compute
`de + dlog q ∧ e + i α ∧ e = 0`.
The ODE is used in `angular_deriv`/`logq_deriv`.
-/

set_option autoImplicit false

public section
noncomputable section
namespace Yamabe.Surgery.ProductGeometry.SurfaceCoframes

open Manifolds Filter Topology

local notation "B" => ℝ × ℝ

variable {P : Type} [TopologicalSpace P] [Space P]
    {U V : ℝ → ℝ} {p : ℝ} {x : Cyl}

private theorem ok_ev (h : Profile.Valid U V p) :
    ∀ᶠ q in 𝓝 p, Profile.Valid U V q := by
  filter_upwards [h.saU.eventually, h.saV.eventually,
    h.saU.continuousAt.eventually (lt_mem_nhds h.pos),
    h.deriv.eventually_nhds] with q hu hv hp hd using ⟨hu,hv,hp,hd⟩

private theorem smoothAt_sqrt (h : Profile.Valid U V p) :
    SmoothAt ⊤ (fun q => Real.sqrt (U q)) p := by
  have a : SmoothAt ⊤ Real.sqrt (U p) := SmoothAt.of_contDiffOn
    (fun _ hy => (contDiffAt_id.sqrt hy).contDiffWithinAt)
    (eventually_ne_nhds h.pos.ne')
  exact a.comp h.saU

private theorem smoothAt_q (h : Profile.Valid U V p) :
    SmoothAt ⊤ (Profile.q U V) p :=
  ((SmoothAt.of_contDiff Real.contDiff_exp).comp h.saV).mul (smoothAt_sqrt h)

private theorem q_pos (h : Profile.Valid U V p) : 0 < Profile.q U V p :=
  mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr h.pos)

private theorem split_frame (U : ℝ → ℝ) :
    Profile.frame U = fun p =>
      Real.sqrt (U p) • complexPair Cyl.dp 0 + (Real.sqrt (U p))⁻¹ • complexPair 0 Cyl.dt := by
  funext p
  unfold Profile.frame
  blade

private theorem smoothAt_frame (h : Profile.Valid U V p) :
    SmoothAt ⊤ (Profile.frame U) p := by
  rw [split_frame]
  have g := smoothAt_sqrt h
  exact (g.smul_const (complexPair Cyl.dp 0)).add
    ((g.inv (Real.sqrt_pos.mpr h.pos).ne').smul_const (complexPair 0 Cyl.dt))

private theorem diff_U (h : Profile.Valid U V p) : DifferentiableAt ℝ U p :=
  h.saU.contDiffAt.differentiableAt (by simp)

private theorem log_diff (h : Profile.Valid U V x.1) :
    Alternating.of1 (diff (fun y : Cyl => Real.log (Profile.q U V y.1)) x) =
      Profile.logSlope U x.1 • Cyl.dp := by
  let f (p : ℝ) := Real.log (Profile.q U V p)
  have slog : SmoothAt ⊤ Real.log (Profile.q U V x.1) := SmoothAt.of_contDiffOn
    (fun _ hy => (Real.contDiffAt_log.mpr hy).contDiffWithinAt)
    (eventually_ne_nhds (q_pos h).ne')

  have sa : SmoothAt 1 f x.1 := (slog.comp (smoothAt_q h)).of_le le_top
  have hd : HasDerivAt f _ x.1 := logq_deriv (diff_U h) h.deriv.self_of_nhds h.pos
  change Alternating.of1 (diff (f ∘ Prod.fst) x) = _
  rw [diff_comp sa smoothAt_id.fst, diff_prod1, diff_selfModel, hd.hasFDerivAt.fderiv]
  ext v
  exact mul_comm _ _

private theorem flat_tors (h : Profile.Valid U V x.1) :
    SurfaceCalibration.weightedTorsion (fun y : Cyl => Profile.frame U y.1)
      (fun y => y.1 • Cyl.dt) (Profile.logSlope U x.1 • Cyl.dp) x = 0 := by
  have hd : HasDerivAt (Profile.frame U)
      ((deriv U x.1 / (2 * Real.sqrt (U x.1))) • complexPair Cyl.dp 0 +
        (x.1 * Real.sqrt (U x.1) - Profile.logSlope U x.1 * (Real.sqrt (U x.1))⁻¹)
          • complexPair 0 Cyl.dt) x.1 := by
    rw [split_frame]
    exact (((diff_U h).hasDerivAt.sqrt h.pos.ne').smul_const (complexPair Cyl.dp 0)).add
      ((angular_deriv (diff_U h) h.pos).smul_const (complexPair 0 Cyl.dt))
  rw [SurfaceCalibration.weightedTorsion, dr_cyl ((smoothAt_frame h).of_le le_top) hd]
  unfold Profile.frame
  blade

private theorem curvature (x : Cyl) :
    exteriorDerivative (fun y : Cyl => y.1 • Cyl.dt) x = Cyl.area := by
  exact dr_cyl (w := fun p => p • Cyl.dt) ((smoothAt_id (x := x.1)).smul_const Cyl.dt)
    (by simpa using (hasDerivAt_id x.1).smul_const Cyl.dt)

private theorem law (h : Profile.Valid U V x.1) :
    SurfaceCalibration.FrameIdentities (fun y : Cyl => profile U V y.1) (fun y => Profile.frame U y.1)
      (fun y => y.1 • Cyl.dt) x where
  weight_pos := q_pos h
  logDerivative := (log_diff h).symm
  curvature := (curvature x).trans (profile_area h.pos).symm
  frame := by
    rw [show (profile U V x.1).logDerivative = Profile.logSlope U x.1 • Cyl.dp from rfl, flat_tors h]
    rfl

private theorem smoothFormFamilyAt_cyl {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : ℝ → Alternating (B) F 1} (h : SmoothAt ⊤ w x.1) (r : P) :
    SmoothFormFamilyAt (fun _ (y : Cyl) => w y.1) r x := by
  exact SmoothAt.comp (va_cyl (h.comp smoothAt_id.fst)) smoothAt_id.snd

theorem profile_shows (h : Profile.Valid U V x.1) (r : P) :
    SurfaceCalibration.LocalFrame (fun _ (y : Cyl) => profile U V y.1)
      (fun _ y => Profile.frame U y.1)
      (fun _ y => y.1 • Cyl.dt) r x where
  smoothWeight := (smoothAt_q h).comp (f := fun z : P × Cyl => z.2.1) (x := (r,x)) smoothAt_id.snd.fst
  smoothFirst := smoothFormFamilyAt_cyl (smoothAt_frame h) r
  smoothConnection := smoothFormFamilyAt_cyl (w := fun p => p • Cyl.dt) ((smoothAt_id (x := x.1)).smul_const Cyl.dt) r
  laws := by
    filter_upwards [continuousAt_snd.fst.eventually (ok_ev h)] with z hz
    exact law hz

theorem profile_regular (h : Profile.Valid U V x.1) (r : P) :
    SurfaceCalibration.RegularAt (fun _ (y : Cyl) => profile U V y.1) r x :=
  ⟨_,_,profile_shows h r⟩

theorem pinchedCollar_shows {s : ℝ} (hs : 0 < s) (r : P) :
    SurfaceCalibration.LocalFrame (fun _ (y : Cyl) => pinchedCollar s y.1)
      (fun _ y => Profile.frame (ToricCorner.ExceptionalProfile.U s) y.1)
      (fun _ y => y.1 • Cyl.dt) r x :=
  profile_shows (pinchedCollar_ok hs) r

theorem pinchedCollar_regular {s : ℝ} (hs : 0 < s) (r : P) :
    SurfaceCalibration.RegularAt (fun _ (y : Cyl) => pinchedCollar s y.1) r x :=
  profile_regular (pinchedCollar_ok hs) r

private theorem hyper_law {c : ℝ} (h : 0 < x.1^2 + c^2) :
    SurfaceCalibration.FrameIdentities (fun y : Cyl => hyper c y.1)
      (fun y => Profile.frame (hyperU c) y.1) (fun y => y.1 • Cyl.dt) x where
  weight_pos := zero_lt_one
  logDerivative := by
    change 0 = Alternating.of1 (diff (fun _ => Real.log 1) x)
    rw [diff_const, Alternating.of1_zero]
  curvature := (curvature x).trans (hyper_area h).symm
  frame := by
    simpa only [profile_hyper h] using (law (hyper_ok h)).frame

theorem hyper_shows {c : ℝ} (h : 0 < x.1^2 + c^2) (r : P) :
    SurfaceCalibration.LocalFrame (fun _ (y : Cyl) => hyper c y.1)
      (fun _ y => complexPair ((hyperH c y.1)⁻¹ • Cyl.dp) (hyperH c y.1 • Cyl.dt))
      (fun _ y => y.1 • Cyl.dt) r x := by
  simp only [← hyper_frame]
  have s := profile_shows (hyper_ok h) r
  refine ⟨smoothAt_const,s.smoothFirst,s.smoothConnection,?_⟩
  filter_upwards [((continuousAt_snd.fst.pow 2).add continuousAt_const).eventually
    (lt_mem_nhds h)] with z hz
  exact hyper_law hz

theorem hyper_regular {c : ℝ} (h : 0 < x.1^2 + c^2) (r : P) :
    SurfaceCalibration.RegularAt (fun _ (y : Cyl) => hyper c y.1) r x :=
  ⟨_,_,hyper_shows h r⟩

end Yamabe.Surgery.ProductGeometry.SurfaceCoframes

end

end

end OAI
