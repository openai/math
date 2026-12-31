module

public import OAI.NumberTheory.Langlands.Tits.TitsLattice
public import OAI.Geometry.Langlands.BTCone.ConeDefs
public import OAI.NumberTheory.Langlands.Tits.TitsCone
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Tits space is a BT cone

The d₂ identity follows from convergence of calls, monotonically along each
pair of rays after normalizing. No residual escape.
-/

namespace OAI.NumberTheory.Langlands.Tits

open Geometry.Langlands

open _root_.Filter Topology BTMetric MeasureTheory

variable {X : Type*} [MetricSpace X] [Lattice X] [Ranked X] [BT X] [BTMetric X]
  [CompleteSpace X] [CAT0 X] [Nonempty X]

public theorem exists_translated (ξ : Tits X) (a : ℝ) :
    ∃ η : Tits X, ∀ (x : X) {t : ℝ}, 0 ≤ t → η.ray x t = shift (ξ.ray x t) (t*a) := by
  let f (x : X) (t : ℝ) := shift (ξ.ray x t) (max t 0 * a)
  have hd (x : X) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      dist (f x s) (f x t) ^ 2 = (s-t)^2 *
        (dist ξ 0 ^ 2 + 2*a*rk ξ + BT.mass X * a^2) := by
    simp only [f, max_eq_left hs, max_eq_left ht]
    rw [dist_shift_left_sq, dist_shift_right_sq, ξ.dist_ray x hs ht, mul_pow, sq_abs,
      rk_shift, rk_ray _ _ hs, rk_ray _ _ ht]
    ring
  let o : X := Classical.ofNonempty
  refine ⟨⟨f, ?_, ?_, ⟨dist (f o 1) (f o 0), dist_nonneg, ?_⟩⟩, ?_⟩
  · intro x t ht
    unfold f
    rw [max_eq_right ht, zero_mul, shift_zero, ξ.ray_nonpos x ht]
  · intro x y t
    unfold f
    rw [dist_shift_shift]
    exact ξ.ray_dist_le ..
  · intro x s t hs ht
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), hd x s t hs ht, mul_pow, sq_abs,
      hd o 1 0 zero_le_one le_rfl]
    ring
  · intro x t ht
    change f x t = _
    simp [f, max_eq_left ht]

public noncomputable def translated (ξ : Tits X) (a : ℝ) := (exists_translated ξ a).choose

theorem ray_translated (ξ : Tits X) (a : ℝ) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    (ξ.translated a).ray x t = shift (ξ.ray x t) (t*a) :=
  (exists_translated ξ a).choose_spec x ht

theorem mct {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {μ : Measure ℝ} (hi : ∀ n, Integrable (f n) μ)
    (hn : ∀ n x, 0 ≤ f n x) (hm : ∀ x, Monotone fun n => f n x)
    (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (B : ℝ) (hb : ∀ n, ∫ x, f n x ∂μ ≤ B) :
    Integrable g μ ∧ Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  suffices h : Integrable g μ from ⟨h, integral_tendsto_of_tendsto_of_monotone hi h
    (.of_forall hm) (.of_forall ht)⟩
  have hg : 0 ≤ᵐ[μ] g := .of_forall fun x => ge_of_tendsto' (ht x) (fun n => hn n x)
  refine ⟨?_, (hasFiniteIntegral_iff_ofReal hg).mpr ?_⟩
  · exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hi n).aestronglyMeasurable) (.of_forall ht)
  · have h := lintegral_tendsto_of_tendsto_of_monotone
      (F := fun x => ENNReal.ofReal (g x))
      (fun n => (hi n).aemeasurable.ennreal_ofReal)
      (.of_forall fun x _ _ h => ENNReal.ofReal_le_ofReal (hm x h))
      (.of_forall fun x => ENNReal.tendsto_ofReal (ht x))
    refine lt_of_le_of_lt (le_of_tendsto' h (fun n => ?_)) (ENNReal.ofReal_lt_top (r := B))
    exact (ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (hn n))).symm.le.trans
      (ENNReal.ofReal_le_ofReal (hb n))

omit [Nonempty X] in
public theorem gap_ray_ratio_mono (ξ η : Tits X) (x : X) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) :
    gap (ξ.ray x s) (η.ray x s) / s ≤ gap (ξ.ray x t) (η.ray x t) / t := by
  have := rankCC X
  have ht := hs.trans_le hst
  have h₁ := (div_pos hs ht).le
  have h₂ := (div_le_one ht).mpr hst
  have h : interp x (ξ.ray x t ⊓ η.ray x t) (s/t) ≤
      interp x (ξ.ray x t) (s/t) ⊓ interp x (η.ray x t) (s/t) :=
    le_inf (BT.interp_mono le_rfl inf_le_left _) (BT.interp_mono le_rfl inf_le_right _)
  rw [div_le_iff₀ hs, ← ξ.interp_ray_div _ hs.le hst,
    ← η.interp_ray_div _ hs.le hst, gap, gap]
  refine (sub_le_sub_left (rk_mono h) _).trans_eq ?_
  rw [BT.rk_interp _ _ h₁ h₂, BT.rk_interp _ _ h₁ h₂]
  ring

open Set

theorem calls (ξ η : Tits X) (x : X) :
    IntegrableOn (fun a => gap ξ (η.translated a)) (Ioi 0) ∧
    Tendsto (fun n : ℕ => sqGap (ξ.ray x (n+1)) (η.ray x (n+1)) / (n+1:ℝ)^2) atTop
      (𝓝 (2 * ∫ a in Ioi 0, gap ξ (η.translated a))) := by
  let t (n : ℕ) : ℝ := n + 1
  have tp (n) : 0 < t n := by unfold t; positivity
  have tt : Tendsto t atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  let f n a := gap (ξ.ray x (t n)) (shift (η.ray x (t n)) (t n*a)) / t n
  have hi (n) : IntegrableOn (f n) (Ioi 0) :=
    ((integrableOn_Ioi_comp_mul_left_iff
      (fun a => gap (ξ.ray x (t n)) (shift (η.ray x (t n)) a)) 0 (tp n)).mpr
        (integrableOn_gap_shift ..)).div_const _
  have hn (n) (a) : 0 ≤ f n a := div_nonneg (gap_nonneg ..) (tp n).le
  have he (n) (a) : f n a = gap (ξ.ray x (t n)) ((η.translated a).ray x (t n)) / t n := by
    rw [ray_translated _ _ _ (tp n).le]
  have hm (a) : Monotone (fun n => f n a) := by
    intro n m h
    dsimp only
    rw [he, he]
    exact gap_ray_ratio_mono _ _ _ (tp n) (by unfold t; gcongr)
  have ht (a) : Tendsto (fun n => f n a) atTop (𝓝 (gap ξ (η.translated a))) := by
    simp_rw [he]
    exact ((ξ.tracks_ray x).tendsto_gap ((η.translated a).tracks_ray x)).comp tt
  have hq (n) : sqGap (ξ.ray x (t n)) (η.ray x (t n)) / t n ^ 2 =
      2 * ∫ a in Ioi 0, f n a := by
    rw [show ∀ x y : ℝ, x / y^2 = x/y/y from fun _ _ => by ring, sqGap_div _ _ (tp n)]
    unfold f
    rw [integral_div]
    ring
  have hb (n) : ∫ a in Ioi 0, f n a ≤ dist ξ η ^ 2 / 2 := by
    rw [le_div_iff₀' (by norm_num : (0:ℝ) < 2), ← hq,
        div_le_iff₀' (pow_pos (tp n) 2), ← mul_pow]
    refine (sqGap_le_d₂_sq ..).trans ?_
    rw [← dist_eq_d₂]
    exact pow_le_pow_left₀ dist_nonneg (ξ.dist_ray_le η x (tp n).le) _
  obtain ⟨ha, h⟩ := mct hi hn hm ht _ hb
  exact ⟨ha, (h.const_mul 2).congr fun n => (hq n).symm⟩

public noncomputable instance : BT (Tits X) where
  mass := BT.mass X
  mass_nonneg := BT.mass_nonneg
  shift := translated
  shift_zero ξ := by
    apply unique (Classical.ofNonempty : X)
    intro s hs; rw [ray_translated _ _ _ hs, mul_zero, shift_zero]
  shift_shift ξ a b := by
    apply unique (Classical.ofNonempty : X)
    intro s hs
    simp only [ray_translated _ _ _ hs, mul_add, shift_shift]
  shift_mono h k x s := by
    rcases le_total s 0 with hs | hs
    · rw [ray_nonpos _ _ hs, ray_nonpos _ _ hs]
    rw [ray_translated _ _ _ hs, ray_translated _ _ _ hs]
    exact shift_mono (ray_mono h ..) (mul_le_mul_of_nonneg_left k hs)
  rk_shift ξ a := by
    have h := (ξ.translated a).rk_ray (Classical.ofNonempty : X) zero_le_one
    rw [ray_translated _ _ _ zero_le_one, rk_shift, rk_ray _ _ zero_le_one] at h
    linarith
  integrable_gap ξ η := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (calls η ξ Classical.ofNonempty).1

public instance : BTMetric (Tits X) where
  dist_eq_d₂ ξ η := by
    rw [← sq_eq_sq₀ dist_nonneg (d₂_nonneg ..), d₂_sq]
    let x : X := Classical.ofNonempty
    have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine tendsto_nhds_unique (((ξ.tendsto_ratio η x x).comp ht).pow 2)
      (((calls ξ η x).2.add (calls η ξ x).2).congr fun n => ?_)
    rw [← add_div, ← BTMetric.dist_sq, ← div_pow]
    rfl

public theorem shift_ray (ξ : Tits X) (a : ℝ) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    (shift ξ a).ray x t = shift (ξ.ray x t) (t*a) :=
  ray_translated ξ a x ht

public theorem Tracks.shift {ξ : Tits X} {f : ℝ → X} (hf : ξ.Tracks f) (a : ℝ) :
    (shift ξ a).Tracks (fun t => shift (f t) (t*a)) := by
  intro x
  refine (hf x).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [shift_ray _ _ _ ht, dist_shift_shift]

public theorem mass : BT.mass (Tits X) = BT.mass X := rfl

public instance : BTCone (Tits X) where
  dilate_mono r _ _ h x t := by
    rw [← dilate_clamp, ← dilate_clamp r,
      dilate_ray _ _ _ (le_max_right ..), dilate_ray _ _ _ (le_max_right ..)]
    exact ray_mono h ..

end OAI.NumberTheory.Langlands.Tits
