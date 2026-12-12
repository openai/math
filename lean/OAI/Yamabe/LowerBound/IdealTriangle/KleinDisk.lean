module

public import OAI.Yamabe.LowerBound.IdealTriangle.Coordinates
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OAI.Yamabe.Manifolds.Space.Basic

/-!
The Klein disk and upper half-plane coordinates induce the same hyperbolic metric.
-/

namespace OAI

public section
noncomputable section

namespace Yamabe.LowerBound.IdealTriangle
open Real Set Filter Topology
open Yamabe.Surgery.Klein
open scoped ContDiff

local notation "B" => ℝ × ℝ
local notation "I" => Fin 3

/-! ## Plane basics -/

theorem barycentric_cont (i : I) : Continuous (barycentric i) := continuous_const.add (continuous_q _)

private theorem barycentric_sum (i : I) (x : B) :
    barycentric i x + barycentric (i + 1) x + barycentric (i - 1) x = 3 := by
  unfold barycentric
  linarith [q_sum i x]

private theorem lorentzSq_dot (x : B) :
    lorentzSq x = 3 - 3/2 * dot x x := by
  simp [lorentzSq, barycentric, q, dot]
  ring

private theorem lorentzSq_coord (i : I) (x : B) :
    lorentzSq x = barycentric i x * (barycentric (i+1) x + barycentric (i-1) x) +
      barycentric (i+1) x * barycentric (i-1) x := by
  fin_cases i <;> simp +decide [lorentzSq, barycentric, q] <;> ring

private theorem barycentric_ext (i : I) {x y : B}
    (he : barycentric i x = barycentric i y) (hz : z i x = z i y) : x = y := by
  apply q_ext
  intro j
  have hc : ∀ i j : I, j = i ∨ j = i+1 ∨ j = i-1 := by decide
  unfold barycentric at he
  unfold z at hz
  rcases hc i j with h|h|h <;> subst j <;> linarith [q_sum i x, q_sum i y]

private theorem normalCoord_fromCoordinates (i : I) (a b : ℝ) : q i (fromEdgeCoords i a b) = a := by
  fin_cases i <;> simp +decide [q, fromEdgeCoords]
  ring

private theorem tangentCoord_fromCoordinates (i : I) (a b : ℝ) : z i (fromEdgeCoords i a b) = b := by
  fin_cases i <;> simp +decide [z, q, fromEdgeCoords] <;> ring

theorem isOpen_kleinDisk : IsOpen kleinDisk :=
  isOpen_lt continuous_const
    ((((barycentric_cont _).mul (barycentric_cont _)).add ((barycentric_cont _).mul (barycentric_cont _))).add
      ((barycentric_cont _).mul (barycentric_cont _)))

theorem subset_kleinDisk : D ⊆ kleinDisk := by
  intro x hx
  show 0 < lorentzSq x
  rw [lorentzSq_dot]
  linarith [show dot x x < 1 from hx]

theorem convex_panelCore : Convex ℝ panelCore := by
  intro x hx y hy a b ha hb hab i
  rw [q_add, q_smul, q_smul]
  exact convex_Ico (-1:ℝ) 1 (hx i) (hy i) ha hb hab

theorem measurableSet_panelCore : MeasurableSet panelCore := by
  rw [panelCore, ofPred_forall]
  apply MeasurableSet.iInter
  exact fun i => (isClosed_le continuous_const (continuous_q i)).measurableSet.inter
    (isOpen_lt (continuous_q i) continuous_const).measurableSet

theorem panelCore_subset : panelCore ⊆ hex :=
  fun _ hx i => abs_le.mpr ⟨(hx i).1,(hx i).2.le⟩

theorem panelCore_subset_chartDomain : panelCore ⊆ D :=
  fun _ hx => (hex_subset_half (panelCore_subset hx)).1.1

theorem cuffRadius_pos {x : B} (hx : x ∈ panelCore) (i : I) : 0 < (toCuff i x).1 := by
  exact ((toCuff_nonneg _ (panelCore_subset_chartDomain hx)).mpr (hx i).2.le).lt_of_ne
    (Ne.symm (mt (toCuff_zero _ (panelCore_subset_chartDomain hx)).mp (hx i).2.ne))

/-! ## Upper half-plane formulas -/

private theorem add_barycentric_pos (i : I) {x : B} (hx : x ∈ kleinDisk) :
    0 < barycentric (i+1) x + barycentric (i-1) x := by
  have h : 0 < lorentzSq x := hx
  rw [lorentzSq_dot, dot_coord i] at h
  have hq : q i x < 2 := by nlinarith
  unfold barycentric
  linarith [q_sum i x]

theorem cuspCoordinates_pos (i : I) {x : B} (hx : x ∈ kleinDisk) : 0 < (cuspCoordinates i x).1 := by
  have hb := add_barycentric_pos i hx
  have hd : 0 < lorentzSq x := hx
  simp only [cuspCoordinates]
  positivity

theorem cuspCoordinates_lower_bound (i : I) {x : B} (hx : x ∈ D) : width <
    (cuspCoordinates i x).1 := by
  have hd : 0 < lorentzSq x := subset_kleinDisk hx
  have hs : √(lorentzSq x) < 2 := by
    rw [sqrt_lt' (by norm_num), lorentzSq_dot, dot_coord i]
    nlinarith
  have hq : q i x < 3/2 := by
    have h : dot x x < 1 := hx
    rw [dot_coord i] at h
    nlinarith
  simp only [width, cuspCoordinates, barycentric, lt_div_iff₀ (sqrt_pos_of_pos hd)]
  linarith [q_sum i x]

theorem barycentric_fromCuspCoordinates (i : I) (w : B) : barycentric i
    (fromCuspCoordinates i w) = 3 - 3*slope w := by
  rw [fromCuspCoordinates, barycentric, normalCoord_fromCoordinates]
  ring

private theorem z_fromCuspCoordinates (i : I) (w : B) :
    z i (fromCuspCoordinates i w) = -12 * slope w * w.2 := tangentCoord_fromCoordinates ..

private theorem barycentric_fromCuspCoordinates_next (i : I) (w : B) :
    barycentric (i+1) (fromCuspCoordinates i w) = 6 * slope w * (1/4 - w.2) := by
  have hs := barycentric_sum i (fromCuspCoordinates i w)
  have hz := z_fromCuspCoordinates i w
  rw [barycentric_fromCuspCoordinates] at hs
  unfold z at hz; unfold barycentric at *
  linarith

private theorem barycentric_fromCuspCoordinates_prev (i : I) (w : B) :
    barycentric (i-1) (fromCuspCoordinates i w) = 6 * slope w * (1/4 + w.2) := by
  have hs := barycentric_sum i (fromCuspCoordinates i w)
  rw [barycentric_fromCuspCoordinates, barycentric_fromCuspCoordinates_next] at hs
  linarith

private theorem slope_pos {w : B} (hw : 0 < w.1) : 0 < slope w := by
  unfold slope
  positivity

theorem barycentric_sign_fromCuspCoordinates_next (i : I) {w : B} (hw : 0 < w.1) :
    SignType.sign (barycentric (i+1) (fromCuspCoordinates i w)) = SignType.sign (1/4 - w.2) := by
  rw [barycentric_fromCuspCoordinates_next, sign_mul, sign_pos (mul_pos (by norm_num) (slope_pos hw)), one_mul]

theorem barycentric_sign_fromCuspCoordinates_prev (i : I) {w : B} (hw : 0 < w.1) :
    SignType.sign (barycentric (i-1) (fromCuspCoordinates i w)) = SignType.sign (1/4 + w.2) := by
  rw [barycentric_fromCuspCoordinates_prev, sign_mul, sign_pos (mul_pos (by norm_num) (slope_pos hw)), one_mul]

theorem barycentric_sign_fromCuspCoordinates (i : I) (w : B) :
    SignType.sign (barycentric i (fromCuspCoordinates i w)) = SignType.sign (1 - w.1^2*(1/16 - w.2^2)) := by
  let D := 4 + w.1^2*(3/4 + 4*w.2^2)
  have hd : 0 < 12 / D := by unfold D; positivity
  rw [barycentric_fromCuspCoordinates, show
    3 - 3 * slope w = 12 / D * (1 - w.1^2*(1/16 - w.2^2))
    by unfold slope D; field_simp; ring]
  rw [sign_mul, sign_pos hd, one_mul]

theorem antitone_barycentric_fromCuspCoordinates (i : I) (t : ℝ) :
    AntitoneOn (fun p ↦ barycentric i (fromCuspCoordinates i (p,t))) (Set.Ici 0) := by
  intro x hx y _ h
  change 0 ≤ x at hx
  simp only [barycentric_fromCuspCoordinates]
  gcongr
  simp only [slope]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [sq_le_sq₀ hx (hx.trans h) |>.mpr h]

theorem fromCuspCoordinates_zero (i : I) {w : B} (hw : w.1 = 0) :
    fromCuspCoordinates i w = vertex i := by
  unfold fromCuspCoordinates vertex slope
  rw [hw]
  simp

private theorem lorentzSq_fromCuspCoordinates (i : I) (w : B) :
    lorentzSq (fromCuspCoordinates i w) = (6*w.1 / (4 + w.1^2*(3/4 + 4*w.2^2)))^2 := by
  rw [lorentzSq_coord i, barycentric_fromCuspCoordinates, barycentric_fromCuspCoordinates_next, barycentric_fromCuspCoordinates_prev]
  unfold slope
  field_simp
  ring

theorem fromCuspCoordinates_kleinDisk (i : I) {w : B} (hw : 0 < w.1) :
    fromCuspCoordinates i w ∈ kleinDisk := by
  show 0 < lorentzSq _
  rw [lorentzSq_fromCuspCoordinates]
  positivity

theorem vertex_notMem (i : I) : vertex i ∉ kleinDisk := by
  show ¬ 0 < lorentzSq (vertex i)
  rw [← fromCuspCoordinates_zero (w := (0,0)) i rfl, lorentzSq_fromCuspCoordinates]
  simp

theorem cuspCoordinates_fromCuspCoordinates (i : I) {w : B} (hw : 0 < w.1) : cuspCoordinates i
    (fromCuspCoordinates i w) = w := by
  rw [cuspCoordinates, barycentric_fromCuspCoordinates_next, barycentric_fromCuspCoordinates_prev,
    lorentzSq_fromCuspCoordinates, sqrt_sq (by positivity)]
  apply Prod.ext
  · unfold slope
    dsimp
    field_simp
    ring
  · rw [div_eq_iff]
    · ring
    · nlinarith [slope_pos hw]

theorem vertex_injective : Function.Injective vertex := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | simp +decide [vertex, fromEdgeCoords] at h; norm_num at h

theorem fromCuspCoordinates_cuspCoordinates (i : I) {x : B} (hx : x ∈ kleinDisk) :
    fromCuspCoordinates i (cuspCoordinates i x) = x := by
  have hb := add_barycentric_pos i hx
  have hd : 0 < lorentzSq x := hx
  have he : slope (cuspCoordinates i x) = (barycentric (i+1) x + barycentric (i-1) x) / 3 := by
    rw [slope, div_eq_div_iff (by positivity) (by norm_num)]
    simp only [cuspCoordinates, div_pow, sq_sqrt hd.le]
    field_simp
    rw [lorentzSq_coord i]
    rw [show barycentric i x = 3 - (barycentric (i+1) x + barycentric (i-1) x) by linarith [barycentric_sum i x]]
    ring
  apply barycentric_ext i
  · rw [barycentric_fromCuspCoordinates, he]
    linarith [barycentric_sum i x]
  · rw [z_fromCuspCoordinates, he]
    simp only [cuspCoordinates]
    field_simp
    unfold barycentric z
    ring

theorem barycentric_sign_cuspCoordinates (i : I) {x : B} (hx : x ∈ kleinDisk) :
    SignType.sign (barycentric (i+1) x) = SignType.sign (1/4 - (cuspCoordinates i x).2) := by
  rw [← barycentric_sign_fromCuspCoordinates_next i (cuspCoordinates_pos i hx), fromCuspCoordinates_cuspCoordinates i hx]

theorem contDiff_fromCuspCoordinates (i : I) : ContDiff ℝ ∞ (fromCuspCoordinates i) := by
  have hs : ContDiff ℝ ∞ slope := by
    unfold slope
    fun_prop (disch := intro x; positivity)
  unfold fromCuspCoordinates
  fin_cases i <;> simp +decide [fromEdgeCoords] <;> fun_prop

private theorem q_smooth (i : I) : ContDiff ℝ ∞ (q i) := by
  unfold q
  split_ifs <;> fun_prop

theorem smooth_cuspCoordinates (i : I) : ContDiffOn ℝ ∞ (cuspCoordinates i) kleinDisk := by
  have cb : ∀ j : I, ContDiff ℝ ∞ (barycentric j) := fun j ↦ contDiff_const.add (q_smooth _)
  have cd : ContDiff ℝ ∞ lorentzSq := by unfold lorentzSq; fun_prop
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  have hb := add_barycentric_pos i hx
  have hd : 0 < lorentzSq x := hx
  unfold cuspCoordinates
  dsimp
  fun_prop (disch := positivity)

/-! ## Reflections -/

private theorem mirror_barycentric (i : I) (x : B) :
    barycentric i (mirror i x) = -(3 * barycentric i x / (3 + 2 * barycentric i x)) := by
  rw [mirror, barycentric, normalCoord_fromCoordinates]
  ring

private theorem mirror_z (i : I) (x : B) :
    z i (mirror i x) = 3 * z i x / (3 + 2 * barycentric i x) := tangentCoord_fromCoordinates ..

private theorem z_next (i : I) (x : B) :
    z (i+1) x = barycentric (i-1) x - barycentric i x := by
  unfold z barycentric
  rw [add_sub_cancel_right, show i+1+1 = i-1 by fin_cases i <;> decide]
  ring

private theorem z_prev (i : I) (x : B) :
    z (i-1) x = barycentric i x - barycentric (i+1) x := by
  unfold z barycentric
  rw [sub_add_cancel, show i-1-1 = i+1 by fin_cases i <;> decide]
  ring

private theorem mirror_den (i j : I) (w : B) :
    0 < 3 + 2 * barycentric j (fromCuspCoordinates i w) := by
  have h := lorentzSq_dot (fromCuspCoordinates i w)
  rw [lorentzSq_fromCuspCoordinates, dot_coord j] at h
  unfold barycentric
  nlinarith

theorem mirror_fromCuspCoordinates_next (i : I) (w : B) :
    mirror (i+1) (fromCuspCoordinates i w) = fromCuspCoordinates i (w.1,1/2-w.2) := by
  apply barycentric_ext (i+1)
  · rw [mirror_barycentric, ← neg_div, div_eq_iff (mirror_den ..).ne']
    simp only [barycentric_fromCuspCoordinates_next, slope]
    field_simp
    ring
  · rw [mirror_z, div_eq_iff (mirror_den ..).ne']
    simp only [z_next, barycentric_fromCuspCoordinates_next, barycentric_fromCuspCoordinates_prev, barycentric_fromCuspCoordinates, slope]
    field_simp
    ring

theorem mirror_fromCuspCoordinates_prev (i : I) (w : B) :
    mirror (i-1) (fromCuspCoordinates i w) = fromCuspCoordinates i (w.1,-1/2-w.2) := by
  apply barycentric_ext (i-1)
  · rw [mirror_barycentric, ← neg_div, div_eq_iff (mirror_den ..).ne']
    simp only [barycentric_fromCuspCoordinates_prev, slope]
    field_simp
    ring
  · rw [mirror_z, div_eq_iff (mirror_den ..).ne']
    simp only [z_prev, barycentric_fromCuspCoordinates_next, barycentric_fromCuspCoordinates_prev, barycentric_fromCuspCoordinates, slope]
    field_simp
    ring

theorem mirror_kleinDisk (i : I) {x : B} (hx : x ∈ kleinDisk) : mirror i x ∈ kleinDisk := by
  rw [← fromCuspCoordinates_cuspCoordinates (i-1) hx,
    show mirror i = mirror (i-1+1) by rw [sub_add_cancel], mirror_fromCuspCoordinates_next]
  exact fromCuspCoordinates_kleinDisk _ (cuspCoordinates_pos _ hx)

theorem cuspCoordinates_mirror_next (i : I) {x : B} (hx : x ∈ kleinDisk) :
    cuspCoordinates i (mirror (i+1) x) = ((cuspCoordinates i x).1,1/2 - (cuspCoordinates i x).2) := by
  nth_rw 1 [← fromCuspCoordinates_cuspCoordinates i hx]
  rw [mirror_fromCuspCoordinates_next, cuspCoordinates_fromCuspCoordinates]
  exact cuspCoordinates_pos _ hx

/-! ## Collar geometry -/

theorem angle_link (i : I) {x : B} (hx : x ∈ D) :
    (cuspCoordinates i x).2 = √3 / 4 * Real.tanh (C * (toCuff i x).2) := by
  obtain ⟨w, rfl⟩ : ∃ w, x = fromCuff i w := ⟨_, (fromCuff_toCuff i hx).symm⟩
  have hb := add_barycentric_pos i (subset_kleinDisk hx)
  rw [toCuff_fromCuff, tanh_eq_sinh_div_cosh]
  simp only [cuspCoordinates]
  rw [div_eq_iff (by positivity)]
  generalize hc : fromCuff i w = x
  rw [show barycentric (i-1) x - barycentric (i+1) x = -z i x by unfold z barycentric; ring,
    show barycentric (i+1) x + barycentric (i-1) x = 3 - barycentric i x by linarith [barycentric_sum i x]]
  rw [← hc, barycentric]
  simp only [fromCuff, fromLorentz, tangentCoord_fromCoordinates, normalCoord_fromCoordinates]
  generalize w.1 / C = s
  generalize C * w.2 = t
  have hr : 0 < √2 * (√(1+s^2) * cosh t) - s := by
    apply sub_pos.mpr
    calc
      s < √(1+s^2) := by
        nlinarith [sqrt_nonneg (1+s^2), sq_sqrt (show 0 ≤ 1+s^2 by positivity)]
      _ ≤ √(1+s^2) * cosh t := le_mul_of_one_le_right (by positivity) (one_le_cosh _)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)
  rw [show √6 = √2 * √3 by rw [← sqrt_mul (by norm_num)]; norm_num]
  rw [← mul_assoc] at hr
  field_simp
  ring

theorem barycentric_sign_cuffCoordinates (i : I) {x : B} (hx : x ∈ D) :
    SignType.sign (barycentric (i+1) x) = SignType.sign (1/4 - (toCuff i x).2) := by
  have h := toSeam_fromCuff_next i (toCuff i x)
  rw [fromCuff_toCuff _ hx] at h
  have hn := toSeam_nonneg (i+1) hx
  have hz := toSeam_zero (i+1) hx
  rw [h, bd_nonneg] at hn
  rw [h, bd_eq_zero] at hz
  have h1 : 0 ≤ barycentric (i+1) x ↔ 0 ≤ 1/4 - (toCuff i x).2 := by
    rw [sub_nonneg, hn]
    unfold barycentric
    constructor <;> intro <;> linarith
  have h2 : barycentric (i+1) x = 0 ↔ 1/4 - (toCuff i x).2 = 0 := by
    rw [sub_eq_zero, eq_comm (a := 1/4), hz]
    unfold barycentric
    constructor <;> intro <;> linarith
  simp only [sign_apply, lt_iff_le_and_ne' (b := (0:ℝ)), ← not_le (a := (0:ℝ)), h1, ne_eq, h2]

/-! ## Metric invariance

The intrinsic expression in the common plane is
`3 dot / (2 discr) + d(discr)^2 / (4 discr^2)`.
-/

private theorem dot_eq_in_coordinates (i : I) (u v : B) :
    dot u v = q i u * q i v / 2 + z i u * z i v / 6 := by
  fin_cases i <;> simp +decide [dot, z, q] <;> ring

private theorem cuspCoordinates_coord (i : I) (x : B) :
    cuspCoordinates i x =
      (2*(2-q i x) / √(lorentzSq x), -z i x / (4*(2-q i x))) := by
  simp only [cuspCoordinates, barycentric, z]
  rw [show 1 + q (i+1) x + (1 + q (i-1) x) = 2 - q i x by linarith [q_sum i x]]
  congr 2
  ring

private theorem q_bound (i : I) {x : B} (hx : x ∈ kleinDisk) : 0 < 2 - q i x := by
  have h := add_barycentric_pos i hx
  unfold barycentric at h
  linarith [q_sum i x]

private theorem deriv_lorentzSq (x u : B) :
    HasDerivAt (fun r : ℝ ↦ lorentzSq (x + r • u)) (-3 * dot x u) 0 := by
  rw [show (fun r : ℝ ↦ lorentzSq (x + r • u)) =
      (fun r ↦ lorentzSq x + (-3 * dot x u) * r + (-3/2 * dot u u) * r^2)
      by funext; simp only [lorentzSq_dot, dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
           smul_eq_mul]; ring]
  have h := hasDerivAt_id' (0 : ℝ)
  simpa using! ((h.const_mul (-3*dot x u)).const_add (lorentzSq x)).add
    ((h.pow 2).const_mul (-3/2 * dot u u))

private theorem deriv_cuspCoordinates (i : I) {x : B} (hx : x ∈ kleinDisk) (u : B) :
    fderiv ℝ (cuspCoordinates i) x u =
      (((-q i u + (2-q i x)*(3*dot x u)/(2*lorentzSq x))*2 / √(lorentzSq x)),
       (-(z i u*(2-q i x) + z i x*q i u)) / (4*(2-q i x)^2)) := by
  let line (r : ℝ) := x + r • u
  have e : line 0 = x := by simp [line]
  have hline : HasDerivAt line u 0 := by
    simpa [line] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x
  have h : HasDerivAt (cuspCoordinates i ∘ line) (fderiv ℝ (cuspCoordinates i) x u) 0 := by
    refine HasFDerivAt.comp_hasDerivAt _ ?_ hline
    rw [e]
    exact (((smooth_cuspCoordinates i).contDiffAt (isOpen_kleinDisk.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt
  apply h.unique
  have hp : 0 < lorentzSq x := hx
  have hq (j : I) : HasDerivAt (fun r ↦ q j (line r)) (q j u) 0 := by
    simp only [line, q_add, q_smul]
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (q j u)).const_add (q j x)
  have hd : HasDerivAt (fun r ↦ lorentzSq (line r)) (-3 * dot x u) 0 := deriv_lorentzSq ..
  have hz : HasDerivAt (fun r ↦ z i (line r)) (z i u) 0 :=
    (hq _).sub (hq _)
  have hb := q_bound i hx
  simp only [Function.comp_def, cuspCoordinates_coord]
  apply HasDerivAt.prodMk
  · convert! (((hq i).const_sub 2).const_mul 2).div
      (hd.sqrt (by rw [e]; positivity)) (by rw [e]; positivity) using 1
    rw [e]
    field_simp
    rw [sq_sqrt hp.le]
    ring
  · convert! hz.neg.div (((hq i).const_sub 2).const_mul 4)
      (by rw [e]; positivity) using 1
    simp only [Pi.neg_apply, e]
    field_simp
    ring

private theorem cuspMetric_common (i : I) {x : B} (hx : x ∈ kleinDisk) (u v : B) :
    cuspInnerProduct (cuspCoordinates i x) (fderiv ℝ (cuspCoordinates i) x u) (fderiv ℝ (cuspCoordinates i) x v) =
    3 * dot u v / (2 * lorentzSq x) + 9 * dot x u * dot x v / (4 * lorentzSq x ^ 2) := by
  rw [cuspCoordinates_coord, deriv_cuspCoordinates i hx, deriv_cuspCoordinates i hx]
  simp only [cuspInnerProduct]
  have hd : 0 < lorentzSq x := hx
  have hb := q_bound i hx
  field_simp
  rw [sq_sqrt hd.le, lorentzSq_dot]
  simp only [dot_eq_in_coordinates i]
  ring

theorem cuspMetric_invariant (i j : I) {x : B} (hx : x ∈ kleinDisk) (u v : B) :
    cuspInnerProduct (cuspCoordinates i x) (fderiv ℝ (cuspCoordinates i) x u) (fderiv ℝ (cuspCoordinates i) x v) =
      cuspInnerProduct (cuspCoordinates j x) (fderiv ℝ (cuspCoordinates j) x u) (fderiv ℝ (cuspCoordinates j) x v) := by
  rw [cuspMetric_common i hx, cuspMetric_common j hx]

/-! ## Local charts -/

open Yamabe.Manifolds

theorem localInverse_cuffCoordinates (i : I) {x : B} (hx : x ∈ D) : LocalInverseAt ⊤ (toCuff i)
    (fromCuff i) x :=
  ⟨SmoothAt.of_eventually_contDiffAt
      ((eventually_mem_set.mpr (isOpen_D.mem_nhds hx)).mono fun _ => contDiffAt_toCuff i),
   SmoothAt.of_contDiff (contDiff_fromCuff i),
   (eventually_mem_set.mpr (isOpen_D.mem_nhds hx)).mono fun _ => fromCuff_toCuff i,
   Eventually.of_forall (toCuff_fromCuff i)⟩

theorem localDiffeomorphismAt_cuffChart (i : I) (w : B) : LocalDiffeomorphismAt ⊤ (fromCuff i) w := by
  have H := localInverse_cuffCoordinates i (fromCuff_mem_D i w)
  exact ⟨toCuff i, SmoothAt.of_contDiff (contDiff_fromCuff i), H.smoothAt,
    Eventually.of_forall (toCuff_fromCuff i), H.left⟩

theorem localInverse_cuspCoordinates (i : I) {x : B} (hx : x ∈ kleinDisk) : LocalInverseAt ⊤
    (cuspCoordinates i) (fromCuspCoordinates i) x :=
  ⟨SmoothAt.of_contDiffOn (smooth_cuspCoordinates i) (isOpen_kleinDisk.mem_nhds hx),
   SmoothAt.of_contDiff (contDiff_fromCuspCoordinates i),
   (eventually_mem_set.mpr (isOpen_kleinDisk.mem_nhds hx)).mono fun _ => fromCuspCoordinates_cuspCoordinates i,
   (continuous_fst.continuousAt.eventually (eventually_gt_nhds (cuspCoordinates_pos i hx))).mono
     fun _ => cuspCoordinates_fromCuspCoordinates i⟩

theorem localDiffeomorphismAt_fromCuspCoordinates (i : I) {w : B} (hw : 0 < w.1) :
    LocalDiffeomorphismAt ⊤ (fromCuspCoordinates i) w := by
  have H := localInverse_cuspCoordinates i (fromCuspCoordinates_kleinDisk i hw)
  refine ⟨cuspCoordinates i, SmoothAt.of_contDiff (contDiff_fromCuspCoordinates i), H.smoothAt, ?_, H.left⟩
  simpa only [cuspCoordinates_fromCuspCoordinates i hw] using H.right

end Yamabe.LowerBound.IdealTriangle

end

end

end OAI
