module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.DiskFrameJetBounds
import OAI.NumberTheory.Transcendence.IteratedPeriods.NormalFrameJets
import OAI.NumberTheory.Transcendence.IteratedPeriods.BlockUnitaryFrames
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDisc
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSEnergy
-- Reuse the private tilt construction + properties.
import all OAI.NumberTheory.Transcendence.MumfordTate.Spec.VChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Uniform jet estimates for polarized frames on horizontal disks

A holomorphic lift into a flag chart has a uniformly bounded derivative
by the Schwarz lemma. Its degree-one part generates an exponential
isometry. A smooth local section corrects the filtration-preserving
part without changing the first derivative or Laplacian of the frame.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods
namespace PolarizedDisk

open Matrix Filter Topology Metric MumfordTate.Spec MumfordTate.H.VHS Pairing OAI.Analysis NormalFrameJet
open scoped Matrix.Norms.Frobenius Laplacian

variable {n : Type} [DecidableEq n] [Fintype n]
  {p : n → ℤ} {B : Pairing n} {F : Filtration n}

/-- A smooth local choice of an isometry inducing the same change in the flag.
    The section is obtained from the local inverse of the chart map. -/
lemma exists_smooth_isometry_section (hf : B.Positive F) :
    ∃ σ, σ 1 = 1 ∧ ContDiffAt ℝ 2 σ 1 ∧ (∀ g, B.Isom (σ g)) ∧
      ∀ᶠ g in 𝓝 (1 : Mat n), push (σ g) F = push g F := by
  let t : Mat n →L[ℝ] Mat n := tilt F B
  let e := fun x => NormedSpace.exp (t x)
  let r := fun x => 1 + (x - t x)
  let f := e * r
  have e0 : e 0 = 1 := by simp [e]
  have r0 : r 0 = 1 := by simp [r]
  have f0 : f 0 = 1 := by simp [f, e0, r0]
  have de : HasFDerivAt e t 0 := by
    have d : HasFDerivAt NormedSpace.exp (1 : Mat n →L[ℝ] Mat n) (t 0) := by
      rw [map_zero]; exact hasFDerivAt_exp_zero
    exact d.comp _ t.hasFDerivAt
  have dr : HasFDerivAt r (1 - t) 0 :=
    (1 - t).hasFDerivAt.const_add 1
  have df : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ _).toContinuousLinearMap) 0 := by
    have d := de.mul' dr
    erw [e0, r0, MulOpposite.op_one, one_smul, one_smul] at d
    have d : HasFDerivAt f (1 - t + t) 0 := d
    rw [sub_add_cancel] at d
    exact d
  have ce : ContDiffAt ℝ 2 e 0 :=
    (NormedSpace.exp_analytic _).contDiffAt.comp _ t.contDiff.contDiffAt
  have cf : ContDiffAt ℝ 2 f 0 := ce.mul (by unfold r; fun_prop)
  let h := cf.localInverse df (by decide)
  have ch : ContDiffAt ℝ 2 h (f 0) := cf.to_localInverse df _
  have h1 : h (f 0) = 0 := cf.localInverse_apply_image df _
  have fh : ∀ᶠ g in 𝓝 (f 0), f (h g) = g :=
    (cf.hasStrictFDerivAt' df (by decide)).eventually_right_inverse
  rw [f0] at ch h1 fh
  refine ⟨e ∘ h, by simp [h1, e0], ?_, fun g => (hf.skew_tilt _).exp, ?_⟩
  · exact ContDiffAt.comp _ (by rwa [h1]) ch
  have l : Tendsto h (𝓝 1) (𝓝 0) := h1 ▸ ch.continuousAt
  have lr : Tendsto (r ∘ h) (𝓝 1) (𝓝 1) := by
    simpa only [r0] using dr.continuousAt.tendsto.comp l
  filter_upwards [fh, lr.eventually (Units.isOpen.mem_nhds isUnit_one)] with g hg u
  have q : push (r (h g)) F = F := by
    refine push_eq_of_maps u (fun _ => le_rfl) fun i v hv => ?_
    unfold r
    rw [add_mulVec, one_mulVec]
    exact add_mem hv (hf.resid_tilt _ i v hv)
  calc
    _ = push (f (h g)) F := by rw [show f = e * r from rfl, Pi.mul_apply, push_mul, q]; rfl
    _ = _ := by rw [hg]

/-- Upper (parabolic) projection. -/
def filtrationPreservingPart (p : n → ℤ) : Mat n →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun g => of (fun i j => if p i - p j < 0 then 0 else g i j)
    map_add' := by
      intros; ext i j; simp only [of_apply, Matrix.add_apply]; split <;> simp
    map_smul' := by
      intros; ext i j
      simp only [of_apply, Matrix.smul_apply, RingHom.id_apply]
      split <;> simp }

omit [DecidableEq n] in
lemma filtrationPreservingPart_eq_self {g : Mat n} (h : ShiftGE p p 0 g) : filtrationPreservingPart p g = g := by
  ext i j
  change (if p i - p j < 0 then 0 else g i j) = g i j
  split
  · exact (h ‹_›).symm
  · rfl

omit [DecidableEq n] in
lemma filtrationPreservingPart_shiftGE (p : n → ℤ) (g : Mat n) : ShiftGE p p 0 (filtrationPreservingPart p g) := by
  intro i j hij
  exact ite_eq_left hij

/-- Realize a filtration-preserving jet by an isometry with vanishing derivative and Laplacian. -/
lemma exists_stationary_isometry {H : ℂ → Mat n} (e : H 0 = 1) (c : ContDiffAt ℝ 2 H 0)
    (d : ∀ v, ShiftGE p p 0 (fderiv ℝ H 0 v)) (l : ShiftGE p p 0 (Δ H 0)) :
    ∃ T, SameLaplacianJet T (fun _ => 1) ∧ (∀ w, (standardPairing p).Isom (T w)) ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), push (T w) (standardFiltration p) = push (H w) (standardFiltration p) := by
  let P := filtrationPreservingPart p
  let A := P ∘ H
  have a : SameLaplacianJet A H := by
    refine ⟨P.contDiff.contDiffAt.comp _ c, c, ?_, ?_, ?_⟩
    · exact filtrationPreservingPart_eq_self (by rw [e]; exact ShiftGE.one)
    · refine (P.hasFDerivAt.comp _ (c.differentiableAt (by decide)).hasFDerivAt).fderiv.trans ?_
      exact ContinuousLinearMap.ext fun v => filtrationPreservingPart_eq_self (d v)
    · exact c.laplacian_CLM_comp_left.trans (filtrationPreservingPart_eq_self l)
  have a0 := a.value.trans e
  have u : ∀ᶠ w in 𝓝 0, IsUnit (A w) :=
    a.left.continuousAt.eventually (Units.isOpen.mem_nhds (by rw [a0]; exact isUnit_one))
  have inv : ContDiffAt ℝ 2 (Ring.inverse ∘ A) 0 :=
    ContDiffAt.comp _ (by rw [a0]; exact contDiffAt_ringInverse ℝ 1) a.left
  let H' w := H w * Ring.inverse (A w)
  have j : SameLaplacianJet H' (fun _ => 1) :=
    (a.symm.mul (.refl inv)).congr .rfl (u.mono fun _ hw => (Ring.mul_inverse_cancel _ hw).symm)
  obtain ⟨σ, s, cs, is, eq⟩ := exists_smooth_isometry_section (PolarizedFlagFrame.standardPairing_frame p).positive
  refine ⟨σ ∘ H', ?_, fun _ => is _, ?_⟩
  · simpa only [s] using! j.postcomp (u := σ) cs
  · have t : Tendsto H' (𝓝 0) (𝓝 1) := j.value ▸ j.left.continuousAt
    filter_upwards [t.eventually eq, u] with w h hw
    have m : H' w * A w = H w := by
      unfold H'
      rw [mul_assoc, Ring.inverse_mul_cancel _ hw, mul_one]
    rw [Function.comp_apply, h, ← m, push_mul (H' w), push_standardFiltration_of_shiftGE hw (filtrationPreservingPart_shiftGE p _)]

section

variable {M : Mat n}

omit [DecidableEq n] [Fintype n] in
lemma shiftHomog_star (m : ShiftHomog p p (-1) M) :
    ShiftHomog p p 1 (star M) := by
  intro i j hij
  change star (M j i) = 0
  rw [m (by omega), star_zero]

lemma standardPairingMatrix_mul_eq_neg (m : ShiftHomog p p (-1) M) :
    standardPairingMatrix p * M = -(M * standardPairingMatrix p) := by
  ext i j
  simp only [standardPairingMatrix, diagonal_mul, Matrix.neg_apply, mul_diagonal]
  by_cases e : p i - p j = -1
  · rw [show p j = p i + 1 by omega, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
    ring
  · simp [m e]

lemma isom_exponential (m : ShiftHomog p p (-1) M) (w : ℂ) :
    (standardPairing p).Isom (exponential M w) := by
  have h := standardPairingMatrix_mul_eq_neg (m.smul w)
  have q := congrArg conjTranspose h
  rw [conjTranspose_neg, conjTranspose_mul, conjTranspose_mul, (PolarizedFlagFrame.isHermitian_standardPairingMatrix p).eq] at q
  apply Skew.exp
  change star (generator M w) * standardPairingMatrix p + standardPairingMatrix p * generator M w = 0
  change star (w • M) * _ = -(_ * star (w • M)) at q
  rw [generator_apply, star_add, star_star, add_mul, mul_add, q, h]
  abel

lemma exists_normal_isometry_jet
    {L : ℂ → Mat n} {D : Mat n} (e : L 0 = 1)
    (a : AnalyticAt ℂ L 0) (d : HasDerivAt L D 0)
    (d₁ : ShiftGE p p (-1) D)
    (m : ShiftHomog p p (-1) M) (r : ShiftGE p p 0 (D - M)) :
    ∃ T, SameLaplacianJet T (exponential M) ∧ (∀ w, (standardPairing p).Isom (T w)) ∧
      ∀ᶠ w in 𝓝 0, push (T w) (standardFiltration p) = push (L w) (standardFiltration p) := by
  have c : ContDiffAt ℝ 2 L 0 := a.harmonicAt.1
  have l : Δ L 0 = 0 := a.harmonicAt.2.self_of_nhds
  have d' (v) : fderiv ℝ L 0 v = v • D := by
    exact DFunLike.congr_fun (d.hasFDerivAt.restrictScalars ℝ).fderiv v
  have mn : ShiftHomog p p (-1) (-M) := by
    simpa using ShiftHomog.zero.sub m
  have s := shiftHomog_star mn
  let H := fun w => exponential (-M) w * L w
  have h : H 0 = 1 := by simp [H, e, exponential_zero]
  have hd (v) : ShiftGE p p 0 (fderiv ℝ H 0 v) := by
    have f : fderiv ℝ H 0 = fderiv ℝ L 0 + generator (-M) := by
      rw [← fderiv_exponential]
      have t := fderiv_fun_mul' ((exponential_contDiffAt (-M)).differentiableAt (by decide))
        (c.differentiableAt (by decide))
      rw [exponential_zero, e, MulOpposite.op_one, one_smul, one_smul] at t
      exact t
    rw [f, _root_.add_apply, d', generator_apply, star_smul, ← add_assoc, ← smul_add, ← sub_eq_add_neg]
    exact (r.smul _).add ((s.ge.down (by decide)).smul _)
  have hl : ShiftGE p p 0 (Δ H 0) := by
    rw [laplacian_mul (exponential_contDiffAt (-M)) c, fderiv_exponential, l, mul_zero, zero_add, e, mul_one,
        laplacian_exponential_mixed, d', d', one_smul, generator_mixed]
    exact (((s.mul mn).ge.add (mn.mul s).ge).smul _).add
      (((s.ge.mul d₁).add (s.ge.mul d₁)).smul _)
  obtain ⟨R, j, i, psh⟩ := exists_stationary_isometry h ((exponential_contDiffAt _).mul c) hd hl
  refine ⟨fun w => exponential M w * R w, ?_, fun w => (isom_exponential m w).mul (i w), ?_⟩
  · simpa only [mul_one] using! (SameLaplacianJet.refl (exponential_contDiffAt M)).mul j
  · filter_upwards [psh] with w hw
    rw [push_mul, hw, ← push_mul]
    unfold H
    rw [← mul_assoc, exponential_mul_neg, one_mul]

end

/-- Positivity and horizontality on the unit ball. -/
structure PositiveHorizontalDisk (B : Pairing n) (G : ℂ → Filtration n) : Prop where
  pos : ∀ z ∈ ball (0 : ℂ) 1, B.Positive (G z)
  horiz : ∀ z ∈ ball (0 : ℂ) 1, Horizontal G z

/-- A uniformly bounded holomorphic lift of a positive horizontal disk. -/
lemma exists_bounded_holomorphicLift (hf : B.Positive F) {U : Set (Mat n)} (hu : U ∈ 𝓝 1) :
    ∃ r > (0 : ℝ), ∀ G, PositiveHorizontalDisk B G → G 0 = F →
      ∃ L : ℂ → Mat n, L 0 = 1 ∧ AnalyticAt ℂ L 0 ∧ ‖deriv L 0‖ ≤ 1 / r ∧
        ∀ z ∈ ball (0 : ℂ) r, L z ∈ U ∧ push (L z) F = G z ∧
          ‖L z - 1‖ ≤ 1 / r * ‖z‖ := by
  classical
  let V := U ∩ closedBall (1 : Mat n) 1
  have hv : V ∈ 𝓝 1 := inter_mem hu (closedBall_mem_nhds _ one_pos)
  have near := hf.flag_near (eventually_iff.mp (hf.chartAt hv))
  obtain ⟨δ, hδ, disc⟩ := Flag.disc (by norm_num : (0 : ℝ) < 1 / 2) (eventually_iff.mp near)
  let r := min δ 1
  have hr : 0 < r := lt_min hδ one_pos
  have sub : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball (min_le_right ..)
  refine ⟨r, hr, fun G h e => ?_⟩
  let a z := if hz : z ∈ ball (0 : ℂ) 1 then (h.pos z hz).flag else hf.flag
  have e' z (hz : z ∈ ball (0 : ℂ) 1) : G z = (a z).fil := by
    dsimp [a]; rw [dite_eq_left hz]; rfl
  have a0 : a 0 = hf.flag :=
    MumfordTate.H.VHS.Flag.ext ((e' 0 (mem_ball_self one_pos)).symm.trans e)
  have ah z (hz : ‖z‖ ≤ 1 / 2) : Horizontal (fun w => (a w).fil) z := by
    have hz' := mem_ball_zero_iff.mpr (hz.trans_lt (by norm_num : (1 : ℝ) / 2 < 1))
    exact (h.horiz z hz').congr ((isOpen_ball.eventually_mem hz').mono e')
  have chart z (hz : z ∈ ball (0 : ℂ) r) : hf.ChartAt (G z) V := by
    have hzδ := (mem_ball_zero_iff.mp hz).le.trans (min_le_left ..)
    obtain ⟨g, cg, eq⟩ := disc a a0 ah z hzδ
    rw [e' z (sub hz), ← eq]
    exact cg
  let L := hf.lift ∘ G
  have L0 : L 0 = 1 := by simp [L, e, hf.lift_self]
  have maps : Set.MapsTo L (ball (0 : ℂ) r) (closedBall (L 0) 1) := by
    rw [L0]; exact fun z hz => (chart z hz).mem.2
  have hol : DifferentiableOn ℂ L (ball (0 : ℂ) r) := by
    intro z hz
    have k := FramedAt.of_horizontal (h.horiz z (sub hz))
      ((isOpen_ball.eventually_mem (sub hz)).mono h.pos)
    -- Chart.lift uses the operator norm; DifferentiableWithinAt depends on topology.
    open scoped Matrix.Norms.Operator in
      exact (k.lift (chart z hz)).differentiableAt.differentiableWithinAt
  refine ⟨L, L0, hol.analyticAt (ball_mem_nhds _ hr),
    Complex.norm_deriv_le_div_of_mapsTo_ball hol maps hr,
    fun z hz => ⟨(chart z hz).mem.1, (chart z hz).push, ?_⟩⟩
  simpa [dist_eq_norm, L0] using! Complex.dist_le_div_mul_dist_of_mapsTo_ball hol maps hz

lemma shiftGE_deriv_lift {G : ℂ → Filtration n} (h : PositiveHorizontalDisk B G) (e : G 0 = standardFiltration p)
    {L : ℂ → Mat n} (a : AnalyticAt ℂ L 0)
    (move : ∀ᶠ w in 𝓝 0, push (L w) (standardFiltration p) = G w) :
    ShiftGE p p (-1) (deriv L 0) := by
  intro i j hij
  let t := mvEval (Pi.single j 1)
  have s : IsSection G 0 (p j) (t ∘ L) := by
    refine ⟨(t.analyticAt _).comp a, move.mono fun w eq => ?_⟩
    rw [← eq]
    exact mulVec_mem_push _ (PolarizedFlagFrame.single_mem_standardFiltration j le_rfl)
  have m := section_lowers isOpen_ball (mem_ball_self one_pos) h.pos h.horiz s 1
  have d : fderiv ℂ (t ∘ L) 0 1 = (deriv L 0) *ᵥ Pi.single j 1 :=
    DFunLike.congr_fun (t.hasFDerivAt.comp _ a.differentiableAt.hasFDerivAt).fderiv 1
  rw [e, d] at m
  simpa using m i (by omega)

lemma norm_shiftPart_le (p : n → ℤ) (k) (D : Mat n) :
    ‖shiftPart p p k D‖ ≤ ‖D‖ := by
  rw [frobenius_norm_def, frobenius_norm_def]
  gcongr with i _ j _
  rw [shiftPart_apply]
  split <;> simp

def polarizedFrames (B : Pairing n) (G : ℂ → Filtration n) (p : n → ℤ) (w : ℂ) :
    Set (GL n ℂ) := {u | PolarizedFlagFrame B (G w) p u.val}

lemma unit_mem_standardFrames {G : ℂ → Filtration n} {w : ℂ} {S : Mat n}
    (i : (standardPairing p).Isom S) (e : push S (standardFiltration p) = G w) :
    i.isUnit.unit ∈ polarizedFrames (standardPairing p) G p w :=
  ⟨i.isUnit, (PolarizedFlagFrame.standardPairing_frame p).step, e, i⟩

lemma exists_standardDiskBounds (p : n → ℤ) :
    ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), ∀ G, PositiveHorizontalDisk (standardPairing p) G → G 0 = standardFiltration p →
      (∀ w, ‖w‖ < r → ∃ u ∈ polarizedFrames (standardPairing p) G p w, ‖u.val - 1‖ ≤ C * ‖w‖) ∧
      ∀ d, HodgeDegreeReversed p d → BoundedFrameJet d (polarizedFrames (standardPairing p) G p) 0 1 C := by
  have hf := (PolarizedFlagFrame.standardPairing_frame p).positive
  obtain ⟨σ, s, cs, is, eq⟩ := exists_smooth_isometry_section hf
  obtain ⟨K, V, hv, lip⟩ := (cs.of_le (by decide)).exists_lipschitzOnWith
  obtain ⟨r, hr, lift⟩ := exists_bounded_holomorphicLift hf (inter_mem hv (eventually_iff.mp eq))
  refine ⟨r, hr, max ((1 / r) ^ 2) (K * (1 / r)), by positivity, fun G h e => ?_⟩
  obtain ⟨L, L0, a, b, v⟩ := lift G h e
  constructor
  · intro w hw
    obtain ⟨⟨lv, psh⟩, move, near⟩ := v w (mem_ball_zero_iff.mpr hw)
    refine ⟨_, unit_mem_standardFrames (is (L w)) (psh.trans move), ?_⟩
    change ‖σ (L w) - 1‖ ≤ _
    calc
      _ ≤ K * ‖L w - 1‖ := by
        simpa [dist_eq_norm, s] using! lip.dist_le_mul _ lv _ (mem_of_mem_nhds hv)
      _ ≤ K * (1 / r * ‖w‖) := by gcongr
      _ ≤ _ := by rw [← mul_assoc]; gcongr; exact le_max_right _ _
  rintro d ⟨k, o⟩
  have move : ∀ᶠ w in 𝓝 0, push (L w) (standardFiltration p) = G w := by
    filter_upwards [ball_mem_nhds _ hr] with w hw using (v w hw).2.1
  have ge := shiftGE_deriv_lift h e a move
  let M := shiftPart p p (-1) (deriv L 0)
  have m : ShiftHomog p p (-1) M := shiftHomog_shiftPart
  obtain ⟨T, j, i, psh⟩ := exists_normal_isometry_jet L0 a a.differentiableAt.hasDerivAt ge m ge.sub_part
  refine ⟨M, ?_, ?_, hasExponentialJet_iff.mpr ⟨fun w => (i w).isUnit.unit, ?_, ?_⟩⟩
  · intro i j hij
    change (d i : ℤ) - d j ≠ 1 at hij
    exact m (by rw [o, o]; omega)
  · exact le_trans (pow_le_pow_left₀ (norm_nonneg _) ((norm_shiftPart_le ..).trans b) _) (le_max_left _ _)
  · filter_upwards [psh, move] with w hw hw'
    rw [zero_add]; exact unit_mem_standardFrames (i w) (hw.trans hw')
  · simpa using! j

lemma PositiveHorizontalDisk.normalize {G : ℂ → Filtration n} (h : PositiveHorizontalDisk B G) {S : Mat n}
    (g : PolarizedFlagFrame B (G 0) p S) :
    PositiveHorizontalDisk (standardPairing p) (fun w => push S⁻¹ (G w)) where
  pos z hz := by
    obtain ⟨T, i, move⟩ := isom_period isOpen_ball (convex_ball _ _).isPreconnected
      h.pos h.horiz (mem_ball_self one_pos) hz
    rw [← move]
    exact (g.normalize (g.move i)).positive
  horiz z hz := horizontal_push (h.horiz z hz) (mat_inv_unit g.isUnit)

lemma exists_horizontalDiskBounds (p : n → ℤ) :
    ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {B : Pairing n} {G : ℂ → Filtration n} {g : GL n ℂ},
      (∀ z, ‖z‖ < 1 → B.Positive (G z) ∧ Horizontal G z) →
      PolarizedFlagFrame B (G 0) p g.val →
      (∀ w, ‖w‖ < r → ∃ u : GL n ℂ,
          PolarizedFlagFrame B (G w) p (g * u).val ∧ ‖u.val - 1‖ ≤ C * ‖w‖) ∧
      ∀ d, HodgeDegreeReversed p d → BoundedFrameJet d (polarizedFrames B G p) 0 g C := by
  obtain ⟨r, hr, C, hC, q⟩ := exists_standardDiskBounds p
  refine ⟨r, hr, C, hC, ?_⟩
  intro B G g h t
  have gd : PositiveHorizontalDisk B G :=
    ⟨fun z hz => (h _ (mem_ball_zero_iff.mp hz)).1, fun z hz => (h _ (mem_ball_zero_iff.mp hz)).2⟩
  obtain ⟨near, jet⟩ := q _ (gd.normalize t) t.normalize_self
  have i : ∀ w, ∀ u ∈ polarizedFrames (standardPairing p) (fun z => push g.val⁻¹ (G z)) p w,
      g * u ∈ polarizedFrames B G p w := by
    intro w u hu
    have m := t.compose_standard hu
    rw [← push_mul, mat_mul_inv t.isUnit, push_one] at m
    exact m
  constructor
  · intro w hw
    obtain ⟨u, m, b⟩ := near w hw
    exact ⟨u, i w u m, b⟩
  · intro d o
    simpa only [mul_one] using transfer g (jet d o) (Eventually.of_forall i)

end PolarizedDisk

/-- Uniform jet, determinant, and compactness estimates for horizontal polarized disks. -/
public theorem DiskFrameJetBounds.holds : DiskFrameJetBounds where
  disk _ := PolarizedDisk.exists_horizontalDiskBounds _
  phase := polarizedFlagFrame_iff_isGradedUnitary
  det := norm_det_inv_mul_eq_one
  precomp := NormalFrameJet.precomp
  transfer _ := NormalFrameJet.transfer _
  growth := NormalFrameJet.growth
  log_eq := frameLogSize_eq_of_isGradedUnitary
  compact_graph _ := isCompact_frameGraph _

end OAI.NumberTheory.Transcendence.IteratedPeriods
