module

public import OAI.Yamabe.LowerBound.IdealTriangle.Coordinates
import OAI.Yamabe.LowerBound.IdealTriangle.KleinDisk
import OAI.Yamabe.Manifolds.LocalInverse
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
Construct an initial panel parametrization by interpolating the angle and the radial
coordinate.
-/

namespace OAI

noncomputable section

namespace Yamabe.LowerBound.IdealTriangle
open Set Filter Topology Real
open Yamabe.Surgery.Klein Yamabe.Manifolds
open scoped ContDiff

local notation "B" => ℝ × ℝ
local notation "I" => Fin 3
local notation "sgn" => SignType.sign

namespace InitialChart

/-! ## Triangular map calculus -/

theorem localDiffeomorphismAt_triangular {F : B → ℝ} (hf : ContDiff ℝ ∞ F) {z : B}
    (h : 0 < deriv (fun x => F (x, z.2)) z.1) :
    LocalDiffeomorphismAt ⊤ (fun w => (F w, w.2)) z := by
  apply (SmoothAt.of_contDiff (hf.prodMk contDiff_snd)).localDiffeomorphismAt_of_bijective_fderiv le_top
  let L := fderiv ℝ F z
  have hd : HasFDerivAt F L z := (hf.differentiable (by simp) z).hasFDerivAt
  have hd₁ : HasDerivAt (fun x => F (x, z.2)) (L (1, 0)) z.1 :=
    hd.comp_hasDerivAt_of_eq _ ((hasDerivAt_id' _).prodMk (hasDerivAt_const ..)) rfl
  rw [hd₁.deriv] at h
  rw [(hd.prodMk hasFDerivAt_snd).fderiv]
  refine (show ∀ M : B →ₗ[ℝ] B, Function.Injective M → Function.Bijective M from
    fun _ hi => ⟨hi, LinearMap.surjective_of_injective hi⟩)
    (L.prod (.snd ℝ ℝ ℝ)).toLinearMap ?_
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨u, v⟩ hv
  obtain rfl : v = 0 := congrArg Prod.snd hv
  have hu : L (u, 0) = 0 := congrArg Prod.fst hv
  rw [show (u, (0 : ℝ)) = u • ((1, 0) : B) by simp, map_smul, smul_eq_mul] at hu
  rw [(mul_eq_zero.mp hu).resolve_right h.ne']
  rfl

/-! ## Cutoff interpolation -/

def cut (r : ℝ) := smoothTransition (32 * r - 1)

theorem cut_smooth : ContDiff ℝ ∞ cut := by
  unfold cut
  fun_prop

theorem cut_mono : Monotone cut :=
  smoothTransition.monotone.comp (show Monotone (fun r => 32 * r - 1) from
    fun _ _ h => by dsimp; linarith)

def mix (r x y : ℝ) := (1 - cut r) * x + cut r * y

theorem mix_lo {r : ℝ} (hr : r ≤ 1/32) (x y : ℝ) : mix r x y = x := by
  have h : cut r = 0 := smoothTransition.zero_of_nonpos (by linarith)
  simp [mix, h]

theorem mix_hi {r : ℝ} (hr : 1/16 ≤ r) (x y : ℝ) : mix r x y = y := by
  have h : cut r = 1 := smoothTransition.one_of_one_le (by linarith)
  simp [mix, h]

theorem mix_mem (r : ℝ) {x y : ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s) : mix r x y ∈ s :=
  hs hx hy (sub_nonneg.mpr (smoothTransition.le_one _)) (smoothTransition.nonneg _)
    (sub_add_cancel ..)

-- Derivative of the blend with identity is again a blend plus an
-- error term we arrange to be nonnegative.
theorem deriv_mix_pos {r g : ℝ → ℝ} {x c : ℝ}
    (hg : 0 < deriv g x) (hc : HasDerivAt (fun t => cut (r t)) c x)
    (h : 0 ≤ c * (g x - x)) :
    0 < deriv (fun t => mix (r t) t (g t)) x := by
  have hd : HasDerivAt g (deriv g x) x :=
    (differentiableAt_of_deriv_ne_zero hg.ne').hasDerivAt
  have hp : 0 < mix (r x) 1 (deriv g x) := mix_mem _ (convex_Ioi _) (zero_lt_one' ℝ) hg
  have hd' : HasDerivAt (fun t => mix (r t) t (g t))
      (mix (r x) 1 (deriv g x) + c * (g x - x)) x := by
    convert! ((hc.const_sub 1).mul (hasDerivAt_id' x)).add (hc.mul hd) using 1
    unfold mix
    ring
  rw [hd'.deriv]
  exact add_pos_of_pos_of_nonneg hp h

/-! ## Unmodified transition -/

def angle (t : ℝ) := √3 / 4 * tanh (C * t)

theorem angle_smooth : ContDiff ℝ ∞ angle := by
  unfold angle
  simp only [tanh_eq_sinh_div_cosh]
  fun_prop (disch := intros; positivity)

theorem angle_deriv (t : ℝ) : 0 < deriv angle t := by
  have h := (hasDerivAt_id' t).const_mul C
  have hd : HasDerivAt angle (√3 / 4 * (C / cosh (C * t)^2)) t := by
    unfold angle
    simp only [tanh_eq_sinh_div_cosh]
    convert! (h.sinh.div h.cosh (cosh_pos _).ne').const_mul (√3 / 4) using 2
    congr 1
    linear_combination -C * cosh_sq_sub_sinh_sq (C * t)
  rw [hd.deriv]
  have := C_pos
  positivity

def radial (i : I) (z : B) := (cuspCoordinates i (fromCuff i z)).1

variable (i : I)

theorem change_coord (z : B) :
    fromCuspCoordinates i (radial i z, angle z.2) = fromCuff i z := by
  have hd := fromCuff_mem_D i z
  have he := angle_link i hd
  rw [toCuff_fromCuff] at he
  unfold angle
  rw [← he]
  exact fromCuspCoordinates_cuspCoordinates i (subset_kleinDisk hd)

theorem radial_smooth : ContDiff ℝ ∞ (radial i) :=
  ((smooth_cuspCoordinates i).comp_contDiff (contDiff_fromCuff i)
    (fun z => subset_kleinDisk (fromCuff_mem_D i z))).fst

theorem radial_large (z : B) : width < radial i z :=
  cuspCoordinates_lower_bound i (fromCuff_mem_D i z)

theorem radial_pos (z : B) : 0 < radial i z :=
  width_pos.trans (radial_large i z)

theorem radial_deriv (r t : ℝ) : 0 < deriv (fun x => radial i (x, t)) r := by
  -- Hold the angle fixed. Along the resulting radial line
  -- there is a left inverse smooth at every point of the image.
  let g x := radial i (x, t)
  let proj p := (toCuff i (fromCuspCoordinates i (p, angle t))).1
  have hinv : Function.LeftInverse proj g := by
    intro x
    change (toCuff i (fromCuspCoordinates i (radial i (x, t), _))).1 = x
    rw [change_coord, toCuff_fromCuff]
  have cg : ContDiff ℝ ∞ g := (radial_smooth i).comp (contDiff_id.prodMk contDiff_const)
  have dp : DifferentiableAt ℝ proj (g r) := by
    let back p := fromCuspCoordinates i (p, angle t)
    have cb : ContDiff ℝ ∞ back :=
      (contDiff_fromCuspCoordinates i).comp (contDiff_id.prodMk contDiff_const)
    have he : back (g r) = fromCuff i (r, t) := change_coord i (r, t)
    have hb : back (g r) ∈ D := he.symm ▸ fromCuff_mem_D i (r, t)
    exact ((contDiffAt_toCuff i hb).comp (g r) cb.contDiffAt).fst.differentiableAt (by simp)
  have hd := deriv_comp r dp (cg.differentiable (by simp) r)
  rw [hinv.id, deriv_id] at hd
  have hne : deriv g r ≠ 0 := right_ne_zero_of_mul (hd ▸ one_ne_zero)
  rcases cg.continuous.strictMono_of_inj hinv.injective with h | h
  · exact h.monotone.deriv_nonneg.lt_of_ne hne.symm
  -- Decreasing would give bar nondecreasing, but bar drops at the cuff.
  exfalso
  have hb : barycentric i (fromCuff i (-1, t)) ≤ barycentric i (fromCuff i (0, t)) := by
    rw [← change_coord i (-1, t), ← change_coord i (0, t)]
    exact antitone_barycentric_fromCuspCoordinates i (angle t) (radial_pos ..).le (radial_pos ..).le
      (h (by norm_num : (-1 : ℝ) < 0)).le
  have hcuff (x : ℝ) : 0 ≤ x ↔ barycentric i (fromCuff i (x, t)) ≤ 1 + 1 := by
    rw [barycentric, add_le_add_iff_left, ← toCuff_nonneg i (fromCuff_mem_D ..), toCuff_fromCuff]
  exact not_le_of_gt (by norm_num) ((hcuff (-1)).mpr (hb.trans ((hcuff 0).mp le_rfl)))

/-! ## Interpolation -/

def newRadius (i : I) (z : B) := mix z.1 z.1 (radial i z)

def newAngle (p t : ℝ) := mix p t (angle t)

def stretch (i : I) (z : B) : B :=
  let p := newRadius i z
  (p, newAngle p z.2)

theorem localDiffeomorphismAt_stretch (z : B) (hz : z.1 < width) : LocalDiffeomorphismAt ⊤
    (stretch i) z := by
  have c := cut_smooth
  have h₁ : LocalDiffeomorphismAt ⊤ (fun w : B => (newRadius i w, w.2)) z := by
    apply localDiffeomorphismAt_triangular
    · have := radial_smooth i
      unfold newRadius mix
      fun_prop
    · exact deriv_mix_pos (r := id) (radial_deriv i z.1 z.2)
        (c.differentiable (by simp) z.1).hasDerivAt
        (mul_nonneg cut_mono.deriv_nonneg (sub_nonneg.mpr (hz.trans (radial_large i z)).le))
  have h₂ (v : B) : LocalDiffeomorphismAt ⊤ (fun w : B => (newAngle w.2 w.1, w.2)) v := by
    apply localDiffeomorphismAt_triangular
    · have := angle_smooth
      unfold newAngle mix
      fun_prop
    · exact deriv_mix_pos (r := fun _ => v.2) (angle_deriv v.1) (hasDerivAt_const ..) (by simp)
  exact LocalDiffeomorphismAt.swap.comp ((h₂ _).comp (LocalDiffeomorphismAt.swap.comp h₁))

theorem stretch_lo {z : B} (hz : z.1 ≤ 1/32) : stretch i z = z := by
  simp [stretch, newAngle, newRadius, mix_lo hz]

theorem stretch_hi {z : B} (hz : 1/16 ≤ z.1) :
    fromCuspCoordinates i (stretch i z) = fromCuff i z := by
  have h : 1/16 ≤ radial i z :=
    le_trans (by norm_num [width]) (radial_large i z).le
  simp only [stretch, newAngle, newRadius, mix_hi hz, mix_hi h, change_coord]

theorem stretch_pos {z : B} (hz : 0 < z.1) : 0 < (stretch i z).1 :=
  mix_mem _ (convex_Ioi _) hz (radial_pos i z)

/-! ## Preservation of the sides -/

theorem angle_side (t : ℝ) :
    sgn (1/4 - t) = sgn (1/4 - angle t) := by
  -- Read the same side of the old hexagon in both coordinates.
  have hd := fromCuff_mem_D 0 (0, t)
  have h := (barycentric_sign_cuffCoordinates 0 hd).symm.trans (barycentric_sign_cuspCoordinates 0 (subset_kleinDisk hd))
  rw [angle_link _ hd, toCuff_fromCuff] at h
  exact h

theorem newAngle_side (p t : ℝ) :
    sgn (1/4 - newAngle p t) = sgn (1/4 - angle t) := by
  have hc (s : SignType) : Convex ℝ {x : ℝ | sgn x = s} := by
    cases s <;> simp only [SignType.zero_eq_zero, SignType.neg_eq_neg_one,
      SignType.pos_eq_one, sign_eq_zero_iff, sign_eq_neg_one_iff, sign_eq_one_iff]
    exacts [convex_singleton _, convex_Iio _, convex_Ioi _]
  rw [show 1/4 - newAngle p t = mix p (1/4 - t) (1/4 - angle t) by
    unfold newAngle mix; ring]
  exact mix_mem _ (hc _) (angle_side t) rfl

theorem newAngle_side' (p t : ℝ) :
    sgn (1/4 + newAngle p t) = sgn (1/4 + angle t) := by
  simpa only [newAngle, mix, angle, mul_neg, tanh_neg, ← neg_add, sub_neg_eq_add] using
    newAngle_side p (-t)

-- Opposite side. Before stretching, its barycentric coordinate
-- is positive throughout this collar.
theorem barycentric_pos_before {z : B} (hw : z.1 < width) : 0 < barycentric i (fromCuff i z) := by
  have hd := fromCuff_mem_D i z
  have ht : 0 < (toSeam i (fromCuff i z)).1 :=
    width_pos.trans (toCuff_apart hd (i := i) (by rwa [toCuff_fromCuff])).1
  rw [barycentric, ← neg_lt_iff_pos_add', lt_iff_le_and_ne', ← toSeam_nonneg i hd, ne_eq, ← toSeam_zero i hd]
  exact ⟨ht.le, ht.ne'⟩

-- If p is small this coordinate automatically stays positive.
theorem barycentric_pos_small {w : B} (hp : 0 < w.1) (hs : w.1 ≤ 1/16) :
    0 < barycentric i (fromCuspCoordinates i w) := by
  rw [← sign_eq_one_iff, barycentric_sign_fromCuspCoordinates, sign_eq_one_iff]
  nlinarith [sq_nonneg (w.1 * w.2)]

theorem barycentric_pos_after {z : B} (hz : 0 < z.1) (hw : z.1 < width) :
    0 < barycentric i (fromCuspCoordinates i (stretch i z)) := by
  have hp : 0 < newRadius i z := stretch_pos i hz
  rcases le_total (newRadius i z) (1/16) with hs | hs
  · exact barycentric_pos_small i (stretch_pos i hz) hs
  -- Otherwise angle fully transitioned; use monotonicity in radius.
  refine (barycentric_pos_before i hw).trans_le ?_
  simp only [stretch, newAngle, mix_hi hs]
  rw [← change_coord]
  exact antitone_barycentric_fromCuspCoordinates i _ hp.le (radial_pos i z).le
    (mix_mem _ (convex_Iic _) (hw.trans (radial_large i z)).le (mem_Iic.mpr le_rfl))

theorem stretch_side {z : B} (hz : 0 < z.1) (hw : z.1 < width) (j : I) :
    sgn (barycentric j (fromCuspCoordinates i (stretch i z))) = sgn (barycentric j (fromCuff i z)) := by
  have cases3 : ∀ i j : I, j = i ∨ j = i + 1 ∨ j = i - 1 := by decide
  have hp : 0 < (radial i z, angle z.2).1 := radial_pos i z
  rcases cases3 i j with rfl | rfl | rfl
  · rw [sign_pos (barycentric_pos_after _ hz hw), sign_pos (barycentric_pos_before _ hw)]
  · rw [← change_coord, barycentric_sign_fromCuspCoordinates_next i hp,
      barycentric_sign_fromCuspCoordinates_next i (stretch_pos i hz)]
    exact newAngle_side ..
  · rw [← change_coord, barycentric_sign_fromCuspCoordinates_prev i hp,
      barycentric_sign_fromCuspCoordinates_prev i (stretch_pos i hz)]
    exact newAngle_side' ..

/-! ## Global parametrization -/

open Classical in
def initialChart (x : B) : B :=
  if h : ∃ i, (toCuff i x).1 < width then
    let j := h.choose
    fromCuspCoordinates j (stretch j (toCuff j x))
  else x

variable {x : B}

theorem initialChart_collar (hd : x ∈ D) (hi : (toCuff i x).1 < width) :
    initialChart x = fromCuspCoordinates i (stretch i (toCuff i x)) := by
  have h : ∃ i, (toCuff i x).1 < width := ⟨i, hi⟩
  have e : h.choose = i := by
    by_contra hn
    exact h.choose_spec.not_gt ((toCuff_apart hd hi).2 _ hn)
  simp only [initialChart, dite_eq_left h, e]

theorem initialChart_bulk (hd : x ∈ D) (hm : ∀ i, 1/16 < (toCuff i x).1) :
    initialChart x = x := by
  unfold initialChart
  split
  · exact (stretch_hi _ (hm _).le).trans (fromCuff_toCuff _ hd)
  · rfl

theorem continuous_cuffCoordinates (hd : x ∈ D) : ContinuousAt (fun y => (toCuff i y).1) x :=
  (contDiffAt_toCuff i hd).continuousAt.fst

theorem initialChart_properties (hx : x ∈ panelCore) :
    LocalDiffeomorphismAt ⊤ initialChart x ∧ initialChart x ∈ kleinDisk ∧
    ∀ j, ∀ᶠ y in 𝓝 x, sgn (barycentric j (initialChart y)) = sgn (barycentric j y) := by
  have hd := panelCore_subset_chartDomain hx
  have hd' := isOpen_D.eventually_mem hd
  by_cases h : ∃ i, (toCuff i x).1 < width
  · obtain ⟨k, hk⟩ := h
    have hp := cuffRadius_pos hx k
    have hu := stretch_pos k hp
    have hk' : ∀ᶠ y in 𝓝 x, (toCuff k y).1 < width := (continuous_cuffCoordinates k hd).eventually_lt continuousAt_const hk
    refine ⟨?_, ?_, fun j => ?_⟩
    · refine (((localDiffeomorphismAt_fromCuspCoordinates k hu).comp (localDiffeomorphismAt_stretch k _ hk)).comp (localInverse_cuffCoordinates k hd).localDiffeomorphismAt).congr ?_
      filter_upwards [hd', hk'] with y hy hy' using initialChart_collar k hy hy'
    · rw [initialChart_collar k hd hk]
      exact fromCuspCoordinates_kleinDisk k hu
    · filter_upwards [hd', hk', (continuous_cuffCoordinates k hd).eventually (eventually_gt_nhds hp)]
        with y hy hy' hy''
      rw [initialChart_collar k hy hy', stretch_side k hy'' hy', fromCuff_toCuff k hy]
  · push Not at h
    have hm : ∀ᶠ y in 𝓝 x, ∀ k, 1/16 < (toCuff k y).1 :=
      eventually_all.mpr fun k => (continuous_cuffCoordinates k hd).eventually
        (eventually_gt_nhds ((show 1/16 < width by norm_num [width]).trans_le (h k)))
    have he : initialChart =ᶠ[𝓝 x] id := by
      filter_upwards [hd', hm] with y hy hy' using initialChart_bulk hy hy'
    refine ⟨LocalDiffeomorphismAt.id.congr he, ?_, fun j => ?_⟩
    · rw [he.eq_of_nhds]
      exact subset_kleinDisk hd
    · filter_upwards [he] with y hy
      rw [hy, id_eq]

end InitialChart

open InitialChart in
/-- Existence of an initial panel parametrization of the ideal triangle. -/
public theorem exists_panelParametrization : ∃ f, PanelParametrization f := by
  refine ⟨initialChart, fun hx => (initialChart_properties hx).1, fun hx => (initialChart_properties hx).2.1,
    fun hx => (initialChart_properties hx).2.2, 1/32, by norm_num, ?_⟩
  intro i x hx hi
  have hd := (hex_subset_half hx).1.1
  filter_upwards [isOpen_D.eventually_mem hd, (continuous_cuffCoordinates i hd).eventually (eventually_lt_nhds hi)]
    with y hy hi'
  rw [initialChart_collar i hy (hi'.trans (by norm_num [width])), stretch_lo i hi'.le,
    Function.comp_apply]

end Yamabe.LowerBound.IdealTriangle

end

end OAI
