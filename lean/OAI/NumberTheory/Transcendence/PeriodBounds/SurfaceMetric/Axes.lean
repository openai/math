module

public import Mathlib.Analysis.Complex.Circle
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoordinateCharts
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.Complex.Schwarz

/-!
# Hyperbolic model: axes and disks

Keel/QuotientMetricLaws proof material. We spin one point to another at equal
distance from I. Then we can use a vertical axis to join any two points.
Under Cayley centered at a point, distance to the point is read off
from radius. We also obtain Schwarz–Pick nonexpansion.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Axis

open UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

section Spins

open Matrix

/- Port/excerpts from OpenAI release (notice above):
CoverFrameCoordinates spin calculations,
ShortenEpochFrameTransport disk coordinates through disk_spin.
-/

/-- Standard orthogonal matrices fixing `I` in the upper half plane. -/
noncomputable def spin (w : Circle) : SL(2, ℝ) :=
  ⟨!![(w : ℂ).re, (w : ℂ).im; -(w : ℂ).im, (w : ℂ).re], by
    simpa [Matrix.det_fin_two, Complex.normSq_apply] using w.normSq_coe⟩

/-- A point in the rotation fiber fixes `I`. -/
theorem spin_fixes_I (w : Circle) : spin w • I = I := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, div_eq_iff (mod_cast denom_ne_zero (spin w) I)]
  simp [spin]
  ring_nf
  simp

/-- The stabilizer equation over the complex numbers determines both diagonal and
both off-diagonal entries of the matrix. -/
private theorem stabilizer_entries (g : SL(2, ℝ)) (h : g • I = I) :
    g 1 1 = g 0 0 ∧ g 1 0 = -g 0 1 := by
  have he := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply, div_eq_iff (mod_cast denom_ne_zero g I)] at he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp [Complex.mul_re, Complex.mul_im] at hr hi
  constructor <;> linarith

/-- Recover the unit complex number from a matrix in the stabilizer. -/
noncomputable def spinOf (g : SL(2, ℝ)) (hg : g • I = I) : Circle :=
  ⟨⟨g 0 0, g 0 1⟩, by
    apply mem_sphere_zero_iff_norm.mpr
    have h := g.property
    rw [Matrix.det_fin_two] at h
    obtain ⟨hd,hc⟩ := stabilizer_entries g hg
    change g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 at h
    rw [hd,hc] at h
    have hs : Complex.normSq (⟨g 0 0, g 0 1⟩ : ℂ) = 1 := by simpa [Complex.normSq_apply] using h
    rw [Complex.normSq_eq_norm_sq] at hs
    nlinarith [norm_nonneg (⟨g 0 0, g 0 1⟩ : ℂ)]⟩

/-- Extracting the circle coordinate and forming its matrix recovers the stabilizer element. -/
theorem spin_spinOf (g : SL(2, ℝ)) (hg : g • I = I) : spin (spinOf g hg) = g := by
  obtain ⟨hd,hc⟩ := stabilizer_entries g hg
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin, spinOf, hc, hd]

noncomputable def diskCoord (z : UpperHalfPlane) : ℂ :=
  ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)

theorem disk_den_ne (z : UpperHalfPlane) : (z : ℂ) + Complex.I ≠ 0 := by
  intro hz
  have h := congrArg Complex.im hz
  simp at h
  linarith only [h,z.im_pos]

theorem disk_injective : Function.Injective diskCoord := by
  intro x y he
  unfold diskCoord at he
  have h := (div_eq_div_iff (disk_den_ne x) (disk_den_ne y)).mp he
  apply UpperHalfPlane.ext
  have h' : ((x : ℂ) - y) * (2 * Complex.I) = 0 := by linear_combination h
  exact sub_eq_zero.mp (mul_eq_zero.mp h' |>.resolve_right (mul_ne_zero (by norm_num) Complex.I_ne_zero))

theorem disk_spin (w : Circle) (z : UpperHalfPlane) :
    diskCoord (spin w • z) = (w : ℂ)^2 * diskCoord z := by
  let a : ℂ := ((w : ℂ).re : ℝ)
  let b : ℂ := ((w : ℂ).im : ℝ)
  let n := a*(z : ℂ)+b
  let d := -b*(z : ℂ)+a
  have hden : d ≠ 0 := by
    have h := denom_ne_zero (spin w) z
    change ((-(w : ℂ).im : ℝ) : ℂ) * (z : ℂ) + ((w : ℂ).re : ℂ) ≠ 0 at h
    simpa only [Complex.ofReal_neg] using h
  have hsm : ((spin w • z : UpperHalfPlane) : ℂ) = n/d := by
    rw [coe_specialLinearGroup_apply]
    change (((w : ℂ).re : ℂ) * (z : ℂ) + ((w : ℂ).im : ℂ)) /
      (((-(w : ℂ).im : ℝ) : ℂ) * (z : ℂ) + ((w : ℂ).re : ℂ)) = _
    rw [Complex.ofReal_neg]
  have hplus : n+Complex.I*d = conj (w : ℂ) * ((z:ℂ)+Complex.I) := by
    have hw : conj (w : ℂ) = a-Complex.I*b := by apply Complex.ext <;> simp [a,b,Complex.mul_re,Complex.mul_im]
    rw [hw]
    dsimp [n,d]
    linear_combination b * Complex.I_mul_I
  have hminus : n-Complex.I*d = (w:ℂ)*((z:ℂ)-Complex.I) := by
    have hw : (w : ℂ) = a+Complex.I*b := by apply Complex.ext <;> simp [a,b,Complex.mul_re,Complex.mul_im]
    rw [hw]
    dsimp [n,d]
    linear_combination b * Complex.I_mul_I
  have hunit : (w:ℂ) * conj (w:ℂ) = 1 := by rw [Complex.mul_conj, Circle.normSq_coe]; norm_num
  unfold diskCoord
  rw [hsm, div_sub' hden, mul_comm d Complex.I, div_add' n Complex.I d hden, div_div_div_cancel_right₀ hden, hplus,hminus]
  have hn : conj (w:ℂ) ≠ 0 := by intro he; simp [he] at hunit
  rw [mul_div_mul_comm]
  congr 1
  apply (div_eq_iff hn).mpr
  linear_combination -(w:ℂ) * hunit

end Spins

open Set Metric Filter
open scoped Topology

theorem radius_strict : StrictMono (fun t : ℝ => Real.tanh (t/2)) := by
  intro a b h
  apply (Real.artanh_lt_artanh_iff
    ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
    ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).mp
  simpa only [Real.artanh_tanh] using div_lt_div_of_pos_right h (show (0 : ℝ) < 2 by norm_num)

def up (t : ℝ) : ℍ := ⟨⟨0, Real.exp t⟩, Real.exp_pos t⟩

lemma up_iso : Isometry up := isometry_vertical_line 0

lemma coe_up (t) : ((up t : ℍ) : ℂ) = Real.exp t * Complex.I := by
  apply Complex.ext <;> simp [up, -Complex.ofReal_exp]

lemma up_zero : up 0 = I := UpperHalfPlane.ext (by simp [coe_up])

lemma dist_up {t : ℝ} (ht : 0 ≤ t) : dist (up t) I = t := by
  rw [← up_zero, up_iso.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht]

lemma norm_disk (x : ℍ) : ‖diskCoord x‖ = Real.tanh (dist x I / 2) := by
  simp [diskCoord, tanh_half_dist, dist_eq_norm]

lemma disk_lt (x : ℍ) : ‖diskCoord x‖ < 1 := by
  rw [norm_disk]
  exact Real.tanh_lt_one _

/-- Spin a point to any desired disk phase. -/
lemma aim {x : ℍ} {z : ℂ} (h : ‖diskCoord x‖ = ‖z‖) :
    ∃ w : Circle, diskCoord (spin w • x) = z := by
  let a := (z.arg - (diskCoord x).arg)/2
  refine ⟨Circle.exp a, ?_⟩
  rw [disk_spin, Circle.coe_exp]
  nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I (diskCoord x)]
  rw [h, mul_left_comm, pow_two, ← Complex.exp_add, ← Complex.exp_add]
  convert! Complex.norm_mul_exp_arg_mul_I z using 3
  unfold a
  push_cast
  ring

lemma axialUp (x y : ℍ) :
    ∃ g : SL(2, ℝ), g • x = I ∧ g • y = up (dist x y) := by
  let f := x.toSL2R⁻¹
  have hx : f • x = I := (inv_smul_eq_iff.mpr x.toSL2R_smul_I.symm)
  have h : ‖diskCoord (f • y)‖ = ‖diskCoord (up (dist x y))‖ := by
    rw [norm_disk, norm_disk, dist_up dist_nonneg, ← hx,
      (isometry_smul ℍ f).dist_eq, dist_comm y x]
  obtain ⟨w, hw⟩ := aim h
  refine ⟨spin w * f, by rw [mul_smul, hx, spin_fixes_I], ?_⟩
  rw [mul_smul]
  exact disk_injective hw

theorem line (x y : ℍ) :
    ∃ f : ℝ → ℍ, Isometry f ∧ f 0 = x ∧ f (dist x y) = y := by
  obtain ⟨g, hx, hy⟩ := axialUp x y
  refine ⟨fun t => g⁻¹ • up t, (isometry_smul ℍ _).comp up_iso, ?_, inv_smul_eq_iff.mpr hy.symm⟩
  exact inv_smul_eq_iff.mpr (up_zero.trans hx.symm)

lemma disk_surj {z : ℂ} (hz : ‖z‖ < 1) : ∃ x, diskCoord x = z := by
  let t := 2 * Real.artanh ‖z‖
  have hm : ‖z‖ ∈ Ioo (-1) 1 :=
    ⟨by linarith only [norm_nonneg z], hz⟩
  have ht : 0 ≤ t :=
    mul_nonneg (by norm_num) (Real.artanh_nonneg (norm_nonneg _))
  have h : ‖diskCoord (up t)‖ = ‖z‖ := by
    rw [norm_disk, dist_up ht, show t/2 = Real.artanh ‖z‖ by dsimp only [t]; ring]
    exact Real.tanh_artanh hm
  obtain ⟨_, hw⟩ := aim h
  exact ⟨_, hw⟩

lemma disk_hol : Hol diskCoord :=
  fun x =>
    let f (z : ℂ) := (z - Complex.I) / (z + Complex.I)
    have h : AnalyticAt ℂ f x :=
      (analyticAt_id.sub analyticAt_const).div
        (analyticAt_id.add analyticAt_const) (disk_den_ne x)
    (holAt_iff_analyticAt.mpr h).comp x (contMDiff_coe _)

lemma smul_hol (g : SL(2, ℝ)) : Hol (fun x : ℍ => g • x) :=
  contMDiff_smul (g := g) (by change 0 < Matrix.det g.val; rw [g.property]; norm_num)

theorem centered (x : ℍ) :
    ∃ c : Tile ℍ, c.source = ball 0 1 ∧ c.target = univ ∧
      ∀ y : ℍ, ‖c.symm y‖ = Real.tanh (dist y x / 2) := by
  let g := x.toSL2R⁻¹
  let f : ℍ → ℂ := fun y => diskCoord (g • y)
  have gx : g • x = I := inv_smul_eq_iff.mpr x.toSL2R_smul_I.symm
  have hf : Hol f := disk_hol.comp (smul_hol g)
  have hi : Function.Injective f := disk_injective.comp (isometry_smul ℍ g).injective
  have hop : IsOpenMap f := by
    apply isOpenMap_iff_nhds_le.mpr
    intro y
    rcases HolAt.constant_or_open (hf y) with h|h
    · obtain ⟨w, hw, hw'⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
        (show ∀ᶠ w in 𝓝[≠] y, w ≠ y from self_mem_nhdsWithin)).exists
      exact (hw' (hi hw)).elim
    · exact h.ge
  let e :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hf.continuous hi hop
    ).toOpenPartialHomeomorph f
  have he : ∀ z ∈ e.target, HolAt e.symm z := by
    intro z hz
    rw [← e.right_inv hz]
    exact holAt_symm (e.map_target hz) (hf _)
  refine ⟨Tile.ofHol e.symm he, ?_, rfl, ?_⟩
  · change f '' univ = ball 0 1
    rw [image_univ]
    ext z
    rw [mem_ball, dist_zero_right]
    constructor
    · rintro ⟨y, rfl⟩
      exact disk_lt _
    · intro h
      obtain ⟨w, rfl⟩ := disk_surj h
      exact ⟨g⁻¹ • w, congrArg diskCoord (smul_inv_smul g w)⟩
  · intro y
    change ‖diskCoord (g • y)‖ = _
    rw [norm_disk, ← gx, (isometry_smul ℍ g).dist_eq]

/-- Schwarz–Pick on the model hyperbolic plane. -/
theorem nonexp {f : ℍ → ℍ} (hf : Hol f) (y x : ℍ) :
    dist (f y) (f x) ≤ dist y x := by
  obtain ⟨c, cs, ct, cr⟩ := centered x
  obtain ⟨d, ds, dt, dr⟩ := centered (f x)
  have tc (w) : w ∈ c.target := ct.symm ▸ mem_univ w
  have td (w) : w ∈ d.target := dt.symm ▸ mem_univ w
  let F := d.symm ∘ f ∘ c
  have cx : c.symm x = 0 := by simpa using cr x
  have cz : c 0 = x := cx ▸ c.right_inv (tc x)
  have z : F 0 = 0 := by
    simpa [F, cz] using dr (f x)
  have a : DifferentiableOn ℂ F (ball 0 1) := by
    rw [← cs]
    exact fun w hw => (c.analytic d hw (hf _) (td _)).differentiableAt.differentiableWithinAt
  have b : MapsTo F (ball 0 1) (closedBall (F 0) 1) := by
    rw [z]
    intro w _
    apply ball_subset_closedBall
    rw [← ds]
    exact d.map_target (td _)
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball a b
    (cs ▸ c.map_target (tc y))
  rw [z] at h
  apply radius_strict.le_iff_le.mp
  simpa [F, c.right_inv (tc y), cr, dr] using h

/-- Disk coordinate formulas, here with the sign
`(I-z)/(I+z)` used for elliptic actions. -/
theorem aperture :
    let f : ℂ → ℂ := fun z => (Complex.I - z) / (Complex.I + z)
    BijOn f {z | 0 < z.im} (ball 0 1) ∧
    ∀ {z : ℂ}, 0 < z.im → AnalyticAt ℂ f z ∧
      2 * ‖deriv f z‖ / (1 - ‖f z‖^2) = z.im⁻¹ := by
  intro f
  have e (x : ℍ) : f x = -diskCoord x := by
    unfold f diskCoord
    rw [← neg_div, neg_sub, add_comm]
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      change f ((⟨x, hx⟩ : ℍ) : ℂ) ∈ _
      rw [e, mem_ball, dist_zero_right, norm_neg]
      exact disk_lt _
    · intro x hx y hy he
      change f ((⟨x, hx⟩ : ℍ) : ℂ) = f ((⟨y, hy⟩ : ℍ) : ℂ) at he
      rw [e, e] at he
      exact congrArg UpperHalfPlane.coe (disk_injective (neg_injective he))
    · intro w hw
      obtain ⟨x, hx⟩ := disk_surj (z := -w) (by simpa [mem_ball] using hw)
      exact ⟨x, x.im_pos, by rw [e, hx, neg_neg]⟩
  intro z hz
  have hd : Complex.I + z ≠ 0 := by
    rw [add_comm]; exact disk_den_ne ⟨z, hz⟩
  constructor
  · unfold f
    fun_prop (disch := assumption)
  have der : HasDerivAt f (- (2 * Complex.I) / (Complex.I + z)^2) z := by
    convert! ((hasDerivAt_id' z).const_sub Complex.I).div
      ((hasDerivAt_id' z).const_add Complex.I) hd using 1
    ring
  have eq : 1 - ‖f z‖^2 = (4 * z.im) / ‖Complex.I + z‖^2 := by
    simp only [f, norm_div, div_pow]
    field_simp
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [der.deriv, eq, norm_div, norm_neg, norm_mul,
    Complex.norm_I, norm_pow, Complex.norm_ofNat]
  field_simp
  ring

private lemma norm_bound (z : ℍ) : ‖(z : ℂ)‖ ≤ z.im * Real.exp (2 * dist I z) := by
  have h : 1 ≤ z.im * Real.exp (dist I z) := by simpa using im_le_im_mul_exp_dist I z
  calc
    _ ≤ dist (z : ℂ) (I : ℂ) + ‖(I : ℂ)‖ := by
      rw [add_comm, dist_eq_norm]; exact norm_le_norm_add_norm_sub' _ _
    _ ≤ Real.exp (dist I z) := by
      grw [dist_coe_le]
      simp [dist_comm z I]
    _ ≤ _ := by
      rw [two_mul, Real.exp_add, ← mul_assoc]
      exact le_mul_of_one_le_left (Real.exp_pos _).le h

private lemma slide {t : ℝ} (ht : 0 ≤ t) :
    ∃ φ, Hol φ ∧ Function.Surjective φ ∧ Isometry φ ∧ φ I = up t ∧
      ∀ z, dist z (φ z) ≤ 2 * Real.exp (2 * dist I z) * t := by
  let a : {x : ℝ // 0 < x} := ⟨Real.exp t, Real.exp_pos _⟩
  have hu : a • I = up t := by
    apply UpperHalfPlane.ext
    rw [coe_pos_real_smul, coe_up]
    rfl
  refine ⟨(a • ·), ?_, ?_, isometry_pos_mul a, hu, ?_⟩
  · intro z
    let f (z : ℍ) := ((a.val : ℂ) * z)
    have hf : HolAt f z := contMDiffAt_const.mul (contMDiff_coe _)
    change HolAt (fun z => ((a • z : ℍ) : ℂ)) z at hf
    simpa only [Function.comp_def, ofComplex_apply] using
      (contMDiffAt_ofComplex (a • z).im_pos).comp z hf
  · intro y
    let b : {x : ℝ // 0 < x} := ⟨a.val⁻¹, inv_pos.mpr a.prop⟩
    refine ⟨b • y, UpperHalfPlane.ext ?_⟩
    exact smul_inv_smul₀ a.prop.ne' (y : ℂ)
  intro z
  rcases le_total t 1 with ht'|ht'
  · rw [dist_comm]
    apply (dist_le_dist_coe_div_sqrt _ _).trans
    rw [pos_real_im, div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos (mul_pos a.prop z.im_pos) z.im_pos))]
    rw [dist_eq_norm, coe_pos_real_smul, show a.val • (z : ℂ) - (z : ℂ) =
      (a.val - 1) • (z : ℂ) by rw [sub_smul, one_smul], norm_smul]
    have h : ‖a.val - 1‖ ≤ 2 * t := by
      simpa [abs_of_nonneg ht] using Real.abs_exp_sub_one_le (x := t) (by rwa [abs_of_nonneg ht])
    have hs : z.im ≤ Real.sqrt (a.val * z.im * z.im) := by
      apply Real.le_sqrt_of_sq_le
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left z.im_pos.le (Real.one_le_exp ht)) z.im_pos.le
    grw [h, norm_bound, ← hs]
    exact le_of_eq (by ring)
  · apply (dist_triangle4 z I (a • I) (a • z)).trans
    rw [(isometry_pos_mul a).dist_eq, hu, dist_comm I (up t), dist_up ht, dist_comm z I]
    have hn : 0 ≤ dist I z := dist_nonneg
    grw [← Real.add_one_le_exp]
    nlinarith

theorem move (x y : ℍ) :
    ∃ φ, Hol φ ∧ Function.Surjective φ ∧ Isometry φ ∧ φ x = y ∧
      ∀ z, dist z (φ z) ≤ 2 * Real.exp (2 * dist x z) * dist x y := by
  obtain ⟨g, gx, gy⟩ := axialUp x y
  obtain ⟨φ, hol, surj, iso, φi, bd⟩ := slide (dist_nonneg (x := x) (y := y))
  refine ⟨fun z => g⁻¹ • φ (g • z), (smul_hol _).comp (hol.comp (smul_hol _)),
    (MulAction.surjective _).comp (surj.comp (MulAction.surjective _)),
    (isometry_smul ℍ _).comp (iso.comp (isometry_smul ℍ _)),
    inv_smul_eq_iff.mpr (by rw [gx, gy, φi]), ?_⟩
  intro z
  change dist z (g⁻¹ • φ (g • z)) ≤ _
  have h := bd (g • z)
  rw [← gx, (isometry_smul ℍ g).dist_eq] at h
  rw [← (isometry_smul ℍ g).dist_eq z _, smul_inv_smul]
  exact h

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Axis
