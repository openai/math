module

public import OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.Puncture
import Mathlib.Analysis.Convex.Contractible
import OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.Stopping
import OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.Energy
import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Analytic
import OAI.Analysis.TensorNorm

/-!
# The path case

We cut the lifted return disk by controlling relative frame coefficients
in a moving basis. To make the derivative coefficients very small,
use a large constant times the desired scale, then undo this change
(a fixed cost).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.DiskReturn

open Metric Set Real PathProfiles Holonomy
open scoped Topology Matrix.Norms.L2Operator

public section

/-! Companion estimate: cost of the connection form. -/
variable (p : Pole) (n : ℕ)

theorem norm_form (x v : ℂ) (b : Bool) :
    ‖form p x v b‖ = ‖v‖ / dist x (puncture p b) := by
  simp [form, puncture, Ring.inverse_eq_inv, dist_eq_norm, div_eq_mul_inv]

theorem norm_omega1_entry (x y dx dy : ℂ) (w v : W n) :
    ‖omega1 p n x y dx dy w v‖ ≤
      (∑ b, ‖dy‖ / dist y (puncture p b)) + ∑ b, ‖dx‖ / dist x (puncture p b) := by
  rw [omega1, Matrix.sub_apply, left_letters, right_letters]
  simp_rw [← norm_form]
  apply (norm_sub_le ..).trans
  apply add_le_add
  all_goals
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun b _ => ?_)
    split
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem norm_omega_entry (z dz : Coord ι → ℂ) (w v : Ix n ι) :
    ‖omega p n z dz w v‖ ≤
      ∑ i, ∑ b, ‖dz i‖ / dist (z i) (puncture p b) := by
  rw [omega, Matrix.sum_apply, Fintype.sum_prod_type]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [slot_eq, Fintype.sum_bool]
  split
  · exact norm_omega1_entry ..
  · rw [norm_zero]; positivity

theorem norm_omega (z dz : Coord ι → ℂ) :
    ‖omega p n z dz‖ ≤ (Fintype.card (Ix n ι) : ℝ)^2 *
      ∑ i, ∑ b, ‖dz i‖ / dist (z i) (puncture p b) := by
  rw [sq]
  exact Matrix.l2_opNorm_le_of_entry _ (norm_omega_entry p n z dz)

theorem norm_omega_single (z : Coord ι → ℂ) (i : Coord ι) (v : ℂ) :
    ‖omega p n z (Pi.single i v)‖ ≤ (Fintype.card (Ix n ι) : ℝ)^2 *
      ∑ b, ‖v‖ / dist (z i) (puncture p b) := by
  apply (norm_omega ..).trans
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ h; simp [Pi.single_eq_of_ne h]
  · simp

end

open Filter
local notation "DD" => closedBall (0 : ℂ) 1

variable {p : Pole} {ι : Type} [Fintype ι] [DecidableEq ι]

public theorem Clear.safe {D : ℝ} {z : ℂ} (h : Clear (puncture p) D z) : Safe p z :=
  ⟨by simpa [puncture] using h.ne false, by simpa [puncture] using h.ne true⟩

-- As in Curves.Taylor.SpectralProof, lift on a ball.
private lemma dots {H B ε : ℝ} {t : ℂ} {x : Dot p} {f : ℂ → ℂ}
    (hf : Returns (puncture p) H B ε x.z t f) :
    ∃ d : ℂ → Dot p, (∀ z ∈ DD, ∀ᶠ w in 𝓝 z, ContinuousAt d w) ∧ d 0 = x ∧
      Returns (puncture p) H B ε x.z t (Dot.z ∘ d) := by
  classical
  obtain ⟨R, hr, ha, hm⟩ := thicken hf.analytic p.safe_open (fun z hz => (hf.core z hz).safe)
  have hs : DD ⊆ ball 0 R := closedBall_subset_ball hr
  have h0 := hs (show (0:ℂ) ∈ DD by simp)
  let F : C(ball (0:ℂ) R, p.C) := ⟨_, (ContinuousOn.domRestrict
    (show ContinuousOn (p.point ∘ f) _ from fun z hz =>
      (p.point_cont (hm hz)).comp_continuousWithinAt (ha.continuousOn z hz)))⟩
  let := (convex_ball (0:ℂ) R).contractibleSpace ⟨_, h0⟩
  let := (convex_ball (0:ℂ) R).locallyPathConnectedSpace
  have hpt : x.pt = F ⟨0,h0⟩ := by
    change x.pt = p.point (f 0)
    rw [hf.center, Dot.z, Pole.point_z]
  obtain ⟨g, g0, he⟩ := (Dot.covering.existsUnique_continuousMap_lifts F _ _ hpt).exists
  let d z := if hz : z ∈ ball 0 R then g ⟨z,hz⟩ else x
  have cd : ContinuousOn d (ball 0 R) := by
    rw [continuousOn_iff_continuous_domRestrict,
      show (ball 0 R).domRestrict d = ⇑g from funext (fun z => dite_eq_left z.property)]
    exact g.continuous
  refine ⟨d, fun z hz => ?_, by simpa only [d, dite_eq_left h0] using g0, hf.congr (fun z hz => ?_)⟩
  · filter_upwards [isOpen_ball.mem_nhds (hs hz)] with w hw
    exact cd.continuousAt (isOpen_ball.mem_nhds hw)
  · filter_upwards [isOpen_ball.mem_nhds (hs hz)] with w hw
    rw [Function.comp_apply, show d w = g ⟨w,hw⟩ from dite_eq_left hw]
    exact (congrArg p.z (congrFun he ⟨w, hw⟩)).trans (p.z_point (hm hw))

variable (n : ℕ) (T : ℝ) (x : Holonomy.Site p ι) (i : Coord ι)

private def rel (e : Dot p) :=
  moving n T (x.slot i e) * (moving n T x)⁻¹

private def coeff (e : Dot p) (j : Ix n ι × Ix n ι) :=
  ((rel n T x i e).val - 1) j.1 j.2

private lemma coeff_zero (j) : coeff n T x i (x i) j = 0 := by
  simp [coeff, rel]

private lemma coeff_der {d : ℂ → Dot p} (hT : T ≠ 0) {z v : ℂ} (hc : ContinuousAt d z)
    (hd : HasDerivAt (Dot.z ∘ d) v z) (j) :
    HasDerivAt (fun t => coeff n T x i (d t) j)
      ((((T:ℂ)⁻¹ • omega p n (x.slot i (d z)).z (Pi.single i v)) *
        (rel n T x i (d z)).val) j.1 j.2) z := by
  let s t := x.slot i (d t)
  have hsc : ContinuousAt s z := (Holonomy.Site.continuous_slot i).continuousAt.comp
    (continuousAt_const.prodMk hc)
  have hsz : HasDerivAt (Holonomy.Site.z ∘ s) (Pi.single i v) z := by
    apply hasDerivAt_pi.mpr
    intro k
    simp only [Function.comp_apply, s, Holonomy.Site.slot_z]
    by_cases h : k = i
    · subst k
      simp only [Function.update_self, Pi.single_eq_same]
      exact hd
    · simp only [Function.update_of_ne h, Pi.single_eq_of_ne h]
      exact hasDerivAt_const ..
  have hm := moving_deriv (deriv_cmp n hsc hsz) hT
  have h := (hm.mul_const (moving n T x)⁻¹.val).sub_const 1
  rw [mul_assoc] at h
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp h j.1) j.2

private lemma coeff_an {d : ℂ → Dot p} (hT : T ≠ 0)
    (hc : ∀ z ∈ DD, ∀ᶠ w in 𝓝 z, ContinuousAt d w)
    (ha : AnalyticOnNhd ℂ (Dot.z ∘ d) DD) (j) :
    AnalyticOnNhd ℂ (fun t => coeff n T x i (d t) j) DD := by
  intro z hz
  have h : {t | ContinuousAt d t ∧ AnalyticAt ℂ (Dot.z ∘ d) t} ∈ 𝓝 z :=
    (hc z hz).and (ha z hz).eventually_analyticAt
  refine DifferentiableOn.analyticAt (fun t ht => ?_) h
  exact (coeff_der n T x i hT ht.1 ht.2.differentiableAt.hasDerivAt j).differentiableAt.differentiableWithinAt

private lemma rel_norm {e : Dot p} (h : ∀ j, ‖coeff n T x i e j‖ ≤ 1) :
    ‖(rel n T x i e).val‖ ≤ (Fintype.card (Ix n ι) : ℝ)^2 * 2 := by
  rw [sq]
  refine Matrix.l2_opNorm_le_of_entry _ (fun j k => ?_)
  let M := (rel n T x i e).val
  change ‖M j k‖ ≤ 2
  rw [← sub_add_cancel M 1, Matrix.add_apply, show (2:ℝ) = 1 + 1 by norm_num]
  refine (norm_add_le ..).trans (add_le_add (h (j,k)) ?_)
  rw [Matrix.one_apply]
  split <;> simp

private lemma coeff_bound {d : ℂ → Dot p} (hT : 0 < T) {z : ℂ}
    (hc : ContinuousAt d z) (hd : DifferentiableAt ℂ (Dot.z ∘ d) z)
    (h : ∀ j, ‖coeff n T x i (d z) j‖ ≤ 1) (j) :
    ‖deriv (fun t => coeff n T x i (d t) j) z‖ ≤
      ((Fintype.card (Ix n ι) : ℝ)^4 * 2 / T) *
        ∑ b, ‖deriv (Dot.z ∘ d) z‖ / dist ((Dot.z ∘ d) z) (puncture p b) := by
  rw [(coeff_der n T x i hT.ne' hc hd.hasDerivAt j).deriv]
  apply (Matrix.norm_entry_le_l2_opNorm ..).trans
  apply (norm_mul_le ..).trans
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (norm_omega_single ..) (by positivity))
    (rel_norm n T x i h) (norm_nonneg _) (by positivity)).trans_eq
  rw [Holonomy.Site.slot_z, Function.update_self, Function.comp_apply]
  ring

private def fee (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (S A : ℝ) :=
  let D : Matrix.GeneralLinearGroup (Ix n ι) ℂ := dil deg S
  ‖D.val‖ * ((Fintype.card (Ix n ι) : ℝ)^2 * 2) * ‖D⁻¹.val‖ * A

private lemma restore {H S A : ℝ} (hh : H ≠ 0) (hs : S ≠ 0) (e : Dot p)
    (hx : ‖(moving n H x).val‖ ≤ A)
    (h : ∀ j, ‖coeff n (H*S) x i e j‖ ≤ 1) :
    ‖(moving n H (x.slot i e)).val‖ ≤ fee n ι S A := by
  let D : Matrix.GeneralLinearGroup (Ix n ι) ℂ := dil deg S
  have hm (y : Holonomy.Site p ι) :
      moving n (H*S) y = D⁻¹ * moving n H y * D := by
    unfold moving
    rw [Complex.ofReal_mul,
      ← move_again _ (by exact_mod_cast hh) (by exact_mod_cast hs)]
    rfl
  have hr : moving n H (x.slot i e) =
      D * rel n (H*S) x i e * D⁻¹ * moving n H x := by
    rw [rel, hm, hm]
    group
  rw [hr, Units.val_mul, Units.val_mul, Units.val_mul]
  unfold fee
  exact (norm_mul_le ..).trans (mul_le_mul ((norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_right ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_left
      (rel_norm n _ x i h) (norm_nonneg _))) (norm_nonneg _))) hx (norm_nonneg _) (by positivity))

private lemma choose_scale {δ B : ℝ} (hd : 0 < δ) (hb : 1 ≤ B) (r : ℝ) :
    ∃ S > 0, ∀ H : ℝ, 0 < H → r / (H*S) ≤ δ / (B*H) := by
  obtain ⟨S, hs⟩ := exists_gt (max 0 (r*B/δ))
  obtain ⟨hs, hr⟩ := max_lt_iff.mp hs
  refine ⟨S, hs, fun H hh => ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp hr) hh]

public theorem PathReturns.of_estimates (w : StoppingDisks) : PathReturns := by
  intro p n ι _ _ A ha ε he
  obtain ⟨B, hb, base⟩ := w.base A ha (ε/2) (half_pos he)
  obtain ⟨δ, hd, cut⟩ := energy (Ix n ι × Ix n ι) w he
  obtain ⟨S, hs, hscale⟩ := choose_scale hd hb ((Fintype.card (Ix n ι) : ℝ)^4 * 2)
  refine ⟨max B (fee n ι S A), hb.trans (le_max_left ..), ?_⟩
  intro H hh x i t hc ht hm
  obtain ⟨f, hf⟩ := base _ H hh _ t hc ht
  obtain ⟨d, cd, d0, hr⟩ := dots hf
  have hp := zero_lt_one.trans_le hh
  let G j z := coeff n (H*S) x i (d z) j
  have h0 j : G j 0 = 0 := by unfold G; rw [d0, coeff_zero]
  obtain ⟨g, hg, g0, gm, hG, hret⟩ :=
    cut (mul_pos (zero_lt_one.trans_le hb) hp) hr G
      (coeff_an n (H*S) x i (mul_pos hp hs).ne' cd hr.analytic) h0
      (fun z hz h j => (coeff_bound n (H*S) x i (mul_pos hp hs) (cd z hz).self_of_nhds
        (hr.analytic z hz).differentiableAt h j).trans
          (mul_le_mul_of_nonneg_right (hscale H hp) (by positivity)))
  refine ⟨d ∘ g, fun z hz => ?_, by simp [g0, d0], ?_,
    hret.mono (mul_le_mul_of_nonneg_right (le_max_left ..) hp.le) le_rfl⟩
  · filter_upwards [(hg z hz).eventually_analyticAt, (hg z hz).continuousAt.eventually
      (cd _ (ball_subset_closedBall (gm hz)))] with y hy hy'
    exact hy'.comp hy.continuousAt
  · exact fun z hz => (restore n x i hp.ne' hs.ne' _ hm (hG z hz)).trans (le_max_right ..)

end OAI.NumberTheory.Transcendence.Schanuel.DiskReturn
