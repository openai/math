module

public import OAI.NumberTheory.Transcendence.Shared.SL2Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Coordinates on SL₂(ℝ)

See `SL2Defs` for conventions. Cartan and Iwasawa decompositions; estimates.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.SL2

open Filter Function Set Topology Matrix
open scoped Matrix.Norms.Elementwise Real

variable (g h : G) (t s r : ℝ)

protected lemma det (g : G) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  rw [← det_fin_two _, SpecialLinearGroup.det_coe]

protected lemma ext (ha : g 0 0 = h 0 0) (hb : g 0 1 = h 0 1)
    (hc : g 1 0 = h 1 0) (hd : g 1 1 = h 1 1) : g = h := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

protected lemma mul_apply (i j : Fin 2) :
    (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

protected lemma val_inv :
    g⁻¹.val = !![g 1 1, -(g 0 1); -(g 1 0), g 0 0] := by
  rw [SpecialLinearGroup.coe_inv, adjugate_fin_two]

lemma val_geo : (geo t).val = !![2 ^ t, 0; 0, (2 ^ t)⁻¹] :=
  SpecialLinearGroup.diag2_coe' (by positivity)

@[simp] lemma geo_00 : geo t 0 0 = 2 ^ t := by simp [val_geo]
@[simp] lemma geo_01 : geo t 0 1 = 0 := by simp [val_geo]
@[simp] lemma geo_10 : geo t 1 0 = 0 := by simp [val_geo]
@[simp] lemma geo_11 : geo t 1 1 = (2 ^ t)⁻¹ := by simp [val_geo]

@[simp] lemma geo_zero : geo 0 = 1 := by
  apply SL2.ext <;> simp

lemma geo_add (s t : ℝ) : geo (s + t) = geo s * geo t := by
  apply SL2.ext <;> rw [SL2.mul_apply] <;> simp [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    mul_comm]

@[simp] lemma geo_inv : (geo t)⁻¹ = geo (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [← geo_add, add_neg_cancel, geo_zero])

@[fun_prop] lemma continuous_geo : Continuous geo := by
  refine IsInducing.subtypeVal.continuous_iff.mpr (continuous_matrix fun i j => ?_)
  change Continuous (fun r : ℝ => geo r i j)
  have hp : Continuous (fun r : ℝ => (2 : ℝ) ^ r) :=
    Real.continuous_const_rpow (by norm_num)
  fin_cases i <;> fin_cases j
  · change Continuous (fun r : ℝ => geo r 0 0)
    exact hp.congr (fun r => (geo_00 r).symm)
  · change Continuous (fun r : ℝ => geo r 0 1)
    exact continuous_const.congr (fun r => (geo_01 r).symm)
  · change Continuous (fun r : ℝ => geo r 1 0)
    exact continuous_const.congr (fun r => (geo_10 r).symm)
  · change Continuous (fun r : ℝ => geo r 1 1)
    exact (hp.inv₀ (fun r => (Real.rpow_pos_of_pos (by norm_num) r).ne')).congr
      (fun r => (geo_11 r).symm)

lemma val_hor : (hor t).val = !![1, t; 0, 1] := rfl

@[simp] lemma hor_00 : hor t 0 0 = 1 := rfl
@[simp] lemma hor_01 : hor t 0 1 = t := rfl
@[simp] lemma hor_10 : hor t 1 0 = 0 := rfl
@[simp] lemma hor_11 : hor t 1 1 = 1 := rfl

@[simp] lemma hor_zero : hor 0 = 1 := by
  apply SL2.ext <;> simp

lemma hor_add (s t : ℝ) : hor (s + t) = hor s * hor t := by
  apply SL2.ext <;> rw [SL2.mul_apply] <;> simp [add_comm]

@[simp] lemma hor_inv : (hor t)⁻¹ = hor (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [← hor_add, add_neg_cancel, hor_zero])

@[fun_prop] lemma continuous_hor : Continuous hor := by
  refine IsInducing.subtypeVal.continuous_iff.mpr (continuous_matrix fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

lemma val_low : (low t).val = !![1, 0; t, 1] := rfl

@[simp] lemma low_00 : low t 0 0 = 1 := rfl
@[simp] lemma low_01 : low t 0 1 = 0 := rfl
@[simp] lemma low_10 : low t 1 0 = t := rfl
@[simp] lemma low_11 : low t 1 1 = 1 := rfl

@[simp] lemma low_zero : low 0 = 1 := by
  apply SL2.ext <;> simp

lemma low_add (s t : ℝ) : low (s + t) = low s * low t := by
  apply SL2.ext <;> rw [SL2.mul_apply] <;> simp [add_comm]

@[simp] lemma low_inv : (low t)⁻¹ = low (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [← low_add, add_neg_cancel, low_zero])

@[fun_prop] lemma continuous_low : Continuous low := by
  refine IsInducing.subtypeVal.continuous_iff.mpr (continuous_matrix fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

lemma val_rot : (rot t).val = !![Real.cos t, - Real.sin t; Real.sin t, Real.cos t] := rfl

@[simp] lemma rot_00 : rot t 0 0 = Real.cos t := rfl
@[simp] lemma rot_01 : rot t 0 1 = - Real.sin t := rfl
@[simp] lemma rot_10 : rot t 1 0 = Real.sin t := rfl
@[simp] lemma rot_11 : rot t 1 1 = Real.cos t := rfl

@[simp] lemma rot_zero : rot 0 = 1 := by
  apply SL2.ext <;> simp

lemma rot_add (s t : ℝ) : rot (s + t) = rot s * rot t := by
  apply SL2.ext <;> rw [SL2.mul_apply] <;> simp [Real.cos_add, Real.sin_add] <;> ring

@[simp] lemma rot_inv : (rot t)⁻¹ = rot (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [← rot_add, add_neg_cancel, rot_zero])

@[fun_prop] lemma continuous_rot : Continuous rot := by
  refine IsInducing.subtypeVal.continuous_iff.mpr (continuous_matrix fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

lemma four_rpow : (4 : ℝ)^t = (2^t)^2 := by
  rw [sq, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)]
  norm_num

lemma geo_mul_hor : geo t * hor r = hor (4^t * r) * geo t := by
  apply SL2.ext <;> rw [SL2.mul_apply, SL2.mul_apply] <;> simp
  rw [four_rpow]
  field_simp

lemma geo_mul_low : geo t * low r = low (r / 4^t) * geo t := by
  apply SL2.ext <;> rw [SL2.mul_apply, SL2.mul_apply] <;> simp
  rw [four_rpow]
  field_simp

lemma hor_mul_geo : hor r * geo t = geo t * hor (r / 4^t) := by
  rw [geo_mul_hor, mul_div_cancel₀ _ (by positivity)]

lemma low_mul_geo : low r * geo t = geo t * low (4^t * r) := by
  rw [geo_mul_low, mul_div_cancel_left₀ _ (by positivity)]

lemma geo_mul_rot_quarter : geo t * rot (π/2) = rot (π/2) * geo (-t) := by
  apply SL2.ext <;> rw [SL2.mul_apply, SL2.mul_apply] <;>
    simp [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

lemma hor_mul_rot_quarter : hor r * rot (π/2) = rot (π/2) * low (-r) := by
  apply SL2.ext <;> rw [SL2.mul_apply, SL2.mul_apply] <;> simp

lemma periodic_rot : Periodic rot (2 * π) := by
  intro t
  apply SL2.ext <;> simp

variable (z : ℂ)

lemma re_act : (act g z).re = g 0 0 * z.re + g 0 1 * z.im := rfl
lemma im_act : (act g z).im = g 1 0 * z.re + g 1 1 * z.im := rfl

lemma act_mul : act (g*h) = (act g).comp (act h) := by
  refine ContinuousLinearMap.ext fun z => Complex.ext ?_ ?_ <;>
    simp only [ContinuousLinearMap.comp_apply, re_act, im_act, SL2.mul_apply] <;> ring

lemma act_mul_apply : act (g*h) z = act g (act h z) := by rw [act_mul]; rfl

@[simp] lemma act_one : act 1 = ContinuousLinearMap.id ℝ ℂ := by
  refine ContinuousLinearMap.ext fun z => Complex.ext ?_ ?_ <;> simp [re_act, im_act]

@[simp] lemma act_inv_act : act g⁻¹ (act g z) = z := by simp [← act_mul_apply]

@[simp] lemma act_act_inv : act g (act g⁻¹ z) = z := by simp [← act_mul_apply]

lemma act_ne_zero {z : ℂ} (hz : z ≠ 0) : act g z ≠ 0 := fun h =>
  hz (by rw [← act_inv_act g z, h, map_zero])

lemma act_rot : act (rot t) z = Complex.exp (t * Complex.I) * z := by
  apply Complex.ext <;> simp [re_act, im_act, sub_eq_add_neg, add_comm]

@[simp] lemma norm_act_rot : ‖act (rot t) z‖ = ‖z‖ := by simp [act_rot]

protected lemma dist_eq : dist g h = ‖g.val - h.val‖ := dist_eq_norm_sub g.val h.val

lemma entry_sub_le_dist (i j : Fin 2) : |g i j - h i j| ≤ dist g h := by
  rw [SL2.dist_eq]
  exact Matrix.norm_entry_le_entrywise_sup_norm (g.val - h.val) (i := i) (j := j)

lemma norm_act_sub_le_dist : ‖act g - act h‖ ≤ 4 * dist g h := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have bd (i : Fin 2) :
      |(g i 0 * z.re + g i 1 * z.im) - (h i 0 * z.re + h i 1 * z.im)| ≤
      dist g h * ‖z‖ + dist g h * ‖z‖ := by
    rw [add_sub_add_comm, ← sub_mul, ← sub_mul]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
    · exact entry_sub_le_dist ..
    · exact Complex.abs_re_le_norm z
    · exact entry_sub_le_dist ..
    · exact Complex.abs_im_le_norm z
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [_root_.sub_apply, Complex.sub_re, Complex.sub_im,
    re_act, re_act, im_act, im_act]
  linarith [bd 0, bd 1]

@[fun_prop] lemma continuous_act : Continuous act :=
  (LipschitzWith.of_dist_le_mul (K := 4) <| by
    intro g h
    simpa [dist_eq_norm_sub] using norm_act_sub_le_dist g h).continuous

@[fun_prop] lemma continuous_stretch : Continuous stretch := continuous_act.norm

lemma norm_act_le : ‖act g z‖ ≤ stretch g * ‖z‖ := (act g).le_opNorm z

lemma stretch_nonneg : 0 ≤ stretch g := norm_nonneg _

lemma stretch_mul_le : stretch (g * h) ≤ stretch g * stretch h := by
  unfold stretch
  rw [act_mul]
  exact ContinuousLinearMap.opNorm_comp_le ..

lemma entry_le (i j : Fin 2) : |g i j| ≤ stretch g := by
  have h1 := norm_act_le g 1
  have h2 := norm_act_le g Complex.I
  rw [norm_one, mul_one] at h1
  rw [Complex.norm_I, mul_one] at h2
  fin_cases i <;> fin_cases j
  · simpa [re_act] using (Complex.abs_re_le_norm _).trans h1
  · simpa [re_act] using (Complex.abs_re_le_norm _).trans h2
  · simpa [im_act] using (Complex.abs_im_le_norm _).trans h1
  · simpa [im_act] using (Complex.abs_im_le_norm _).trans h2

@[simp] lemma stretch_one : stretch 1 = 1 := by simp [stretch]

private lemma stretch_rot_le : stretch (rot t) ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp)

@[simp] lemma stretch_rot_mul : stretch (rot t * g) = stretch g := by
  have le (t) (h) := (stretch_mul_le (rot t) h).trans <|
    mul_le_of_le_one_left (stretch_nonneg h) (stretch_rot_le t)
  exact (le t g).antisymm (by simpa [← mul_assoc, ← rot_add] using le (-t) (rot t * g))

@[simp] lemma stretch_mul_rot : stretch (g * rot t) = stretch g := by
  have le (h) (t) := (stretch_mul_le h (rot t)).trans <|
    mul_le_of_le_one_right (stretch_nonneg h) (stretch_rot_le t)
  exact (le g t).antisymm (by simpa [mul_assoc, ← rot_add] using le (g * rot t) (-t))

@[simp] lemma stretch_rot : stretch (rot t) = 1 := by
  simpa only [one_mul, stretch_one] using stretch_mul_rot 1 t

lemma stretch_geo_of_nonneg {t : ℝ} (ht : 0 ≤ t) : stretch (geo t) = 2^t := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_)
    (by simpa using (le_abs_self _).trans (entry_le (geo t) 0 0))
  refine le_of_sq_le_sq ?_ (by positivity)
  simp only [Complex.sq_norm, Complex.normSq_apply, re_act, im_act]
  simp
  have ho : 1 ≤ (2:ℝ)^t := Real.one_le_rpow (by norm_num) ht
  have : ((2:ℝ)^t)⁻¹ ^ 2 * z.im ^ 2 ≤ ((2:ℝ)^t)^2 * z.im ^ 2 := by
    gcongr
    exact (inv_le_one_of_one_le₀ ho).trans ho
  rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
  nlinarith

lemma stretch_geo : stretch (geo t) = 2 ^ |t| := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h, stretch_geo_of_nonneg h]
  rw [abs_of_nonpos h, ← stretch_mul_rot (geo t) (π/2),
    geo_mul_rot_quarter, stretch_rot_mul, stretch_geo_of_nonneg (neg_nonneg.mpr h)]

lemma triangular {g : G} {t : ℝ} (h : g 1 0 = 0) (ht : 2 ^ t = g 0 0) :
    g = geo t * hor (g 0 1 / 2^t) := by
  have hd := SL2.det g
  rw [h, ← ht, mul_zero, sub_zero] at hd
  apply SL2.ext <;> rw [SL2.mul_apply] <;> simp
  · exact ht.symm
  · rw [mul_div_cancel₀ _ (by positivity)]
  · exact h
  · exact (eq_inv_of_mul_eq_one_right hd)

lemma iwasawa : ∃ s r : ℝ, g = rot s * geo (Real.logb 2 ‖act g 1‖) * hor r := by
  let s := (act g 1).arg
  let t := Real.logb 2 ‖act g 1‖
  let h := (rot s)⁻¹ * g
  have h₁ : act (rot s) ‖act g 1‖ = act g 1 := by
    rw [act_rot, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I _
  have h₂ : act h 1 = ‖act g 1‖ := by
    simpa [h, act_mul_apply, ← rot_inv] using (congrArg (act (rot s)⁻¹) h₁).symm
  have h₃ : h 1 0 = 0 := by simpa [im_act] using congrArg Complex.im h₂
  have h₄ : 2^t = h 0 0 := by
    unfold t
    rw [Real.rpow_logb (by norm_num) (by norm_num)
      (norm_pos_iff.mpr (act_ne_zero _ one_ne_zero))]
    simpa [re_act] using congrArg Complex.re h₂.symm
  exact ⟨s, _, by rw [mul_assoc]; exact (inv_mul_eq_iff_eq_mul).mp (triangular h₃ h₄)⟩

private def dot (g : G) : ℝ := g 0 0 * g 0 1 + g 1 0 * g 1 1

private lemma exists_dot_zero : ∃ t : ℝ, dot (g * rot t) = 0 := by
  have hc : Continuous (fun t => dot (g * rot t)) := by unfold dot; fun_prop
  have hn : dot (g * rot (π/2)) = -dot g := by simp [dot, SL2.mul_apply]; ring
  rcases le_total (dot g) 0 with h|h
  · exact intermediate_value_univ 0 (π/2) hc (by simpa [mem_Icc, hn])
  · exact intermediate_value_univ (π/2) 0 hc (by simpa [mem_Icc, hn])

private lemma dot_rot (θ : ℝ) : dot (rot θ * g) = dot g := by
  calc
    _ = dot g * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
      simp only [dot, SL2.mul_apply, rot_00, rot_01, rot_10, rot_11]
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

private lemma kak_raw : ∃ θ t φ, g = rot θ * geo t * rot φ := by
  obtain ⟨r,hr⟩ := exists_dot_zero g
  obtain ⟨θ,s,h⟩ := iwasawa (g * rot r)
  generalize Real.logb .. = t at h
  rw [mul_assoc] at h
  rw [h, dot_rot] at hr
  have hp : (2 : ℝ)^t ≠ 0 := by positivity
  have : s = 0 := by simpa [dot, SL2.mul_apply, hp] using hr
  rw [this, hor_zero, mul_one] at h
  exact ⟨θ, t, -r, by rw [← h, mul_assoc, ← rot_add, add_neg_cancel, rot_zero, mul_one]⟩

lemma kak : ∃ θ t φ, 0 ≤ t ∧ g = rot θ * geo t * rot φ := by
  obtain ⟨θ, t, φ, rfl⟩ := kak_raw g
  rcases le_total 0 t with h|h
  · exact ⟨_,_,_,h,rfl⟩
  · refine ⟨θ + π/2, -t, -(π/2) + φ, neg_nonneg.mpr h, ?_⟩
    rw [rot_add, mul_assoc (rot θ) (rot (π / 2)), ← geo_mul_rot_quarter]
    simp only [mul_assoc, ← rot_add, add_neg_cancel_left]

lemma one_le_stretch : 1 ≤ stretch g := by
  obtain ⟨_,_,_,_,rfl⟩ := kak g
  rw [stretch_mul_rot, stretch_rot_mul, stretch_geo]
  exact Real.one_le_rpow (by norm_num) (abs_nonneg _)

lemma stretch_pos : 0 < stretch g := lt_of_lt_of_le zero_lt_one (one_le_stretch g)

@[simp] lemma stretch_inv : stretch g⁻¹ = stretch g := by
  obtain ⟨_,_,_,_,rfl⟩ := kak g
  simp [stretch_geo]

lemma isCompact_rot : IsCompact (range rot) := by
  rw [← periodic_rot.image_Icc (by positivity) 0]
  exact isCompact_Icc.image continuous_rot

scoped instance : ProperSpace G where
  isCompact_closedBall g r :=
    SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage
      (isCompact_closedBall g.val r)

scoped instance : PathConnectedSpace G :=
  have sur : Surjective (fun p : ℝ × ℝ × ℝ => rot p.1 * geo p.2.1 * rot p.2.2) := by
    intro g
    obtain ⟨θ,t,φ,_,rfl⟩ := kak g
    exact ⟨(θ,t,φ),rfl⟩
  sur.pathConnectedSpace (by fun_prop)

lemma norm_val_le : ‖g.val‖ ≤ stretch g :=
  (Matrix.norm_le_iff (stretch_nonneg _)).mpr (entry_le g)

lemma dist_one_le : dist g 1 ≤ stretch g + 1 := by
  rw [SL2.dist_eq]
  simpa only [stretch_one] using
    (norm_sub_le g.val (1:G).val).trans (add_le_add (norm_val_le g) (norm_val_le 1))

lemma isCompact_stretch_le (r : ℝ) : IsCompact {g : G | stretch g ≤ r} :=
  (isCompact_closedBall (1:G) (r+1)).of_isClosed_subset
    (isClosed_le continuous_stretch continuous_const)
    (fun g hg => (dist_one_le g).trans (by gcongr; exact hg))

lemma hor_eq_transvection :
    hor r = SpecialLinearGroup.transvection zero_ne_one r := by
  apply SL2.ext <;>
    simp [SpecialLinearGroup.transvection_coe]

lemma low_eq_transvection :
    low r = SpecialLinearGroup.transvection one_ne_zero r := by
  apply SL2.ext <;>
    simp [SpecialLinearGroup.transvection_coe]

@[elab_as_elim]
lemma induction_hr (P : G → Prop)
    (hor : ∀ r, P (hor r))
    (low : ∀ r, P (low r))
    (mul : ∀ x y, P x → P y → P (x * y)) (g : G) : P g := by
  refine Matrix.SL2.transvection_induction P ?_ mul g
  intro i j h c
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · simpa only [hor_eq_transvection] using! hor c
  · simpa only [low_eq_transvection] using! low c
  · exact (h rfl).elim

protected lemma dist_le_iff {r : ℝ} (hr : 0 ≤ r) :
    dist g h ≤ r ↔ ∀ i j : Fin 2, |g i j - h i j| ≤ r := by
  rw [SL2.dist_eq]
  exact Matrix.norm_le_iff hr

lemma dist_hor (x y : ℝ) : dist (hor x) (hor y) = dist x y := by
  rw [Real.dist_eq]
  apply le_antisymm
  · rw [SL2.dist_le_iff _ _ (abs_nonneg _)]
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  · exact entry_sub_le_dist (hor x) (hor y) 0 1

lemma dist_low (x y : ℝ) : dist (low x) (low y) = dist x y := by
  rw [Real.dist_eq]
  apply le_antisymm
  · rw [SL2.dist_le_iff _ _ (abs_nonneg _)]
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  · exact entry_sub_le_dist (low x) (low y) 1 0

lemma dist_hor_one : dist (hor r) 1 = |r| := by simpa using dist_hor r 0

lemma dist_low_one : dist (low r) 1 = |r| := by simpa using dist_low r 0

lemma dist_rot_le (x y : ℝ) : dist (rot x) (rot y) ≤ dist x y := by
  rw [SL2.dist_le_iff _ _ dist_nonneg, Real.dist_eq]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, rot_00, rot_01, rot_10, rot_11,
      ← neg_sub', abs_neg] <;>
    first | exact Real.abs_cos_sub_cos_le _ _ | exact Real.abs_sin_sub_sin_le _ _

lemma stretch_hor_le : stretch (hor r) ≤ 1 + |r| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have eq : act (hor r) z = z + ((r * z.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [re_act, im_act]
  rw [eq, add_mul, one_mul]
  refine (norm_add_le ..).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  gcongr
  exact Complex.abs_im_le_norm z

lemma stretch_low_le : stretch (low r) ≤ 1 + |r| := by
  simpa [hor_mul_rot_quarter] using
    (stretch_mul_rot (hor (-r)) (π/2)).trans_le (stretch_hor_le (-r))

protected lemma dist_mul_left_le (u g h : G) :
    dist (u*g) (u*h) ≤ 2 * stretch u * dist g h := by
  have := stretch_pos u
  rw [SL2.dist_le_iff _ _ (by positivity)]
  intro i j
  rw [SL2.mul_apply, SL2.mul_apply, add_sub_add_comm, ← mul_sub, ← mul_sub]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, two_mul, add_mul]
  gcongr
  all_goals first | exact entry_le .. | exact entry_sub_le_dist ..

protected lemma dist_mul_right_le (u g h : G) :
    dist (g*u) (h*u) ≤ dist g h * (2 * stretch u) := by
  have := stretch_pos u
  rw [SL2.dist_le_iff _ _ (by positivity)]
  intro i j
  rw [SL2.mul_apply, SL2.mul_apply, add_sub_add_comm, ← sub_mul, ← sub_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, two_mul, mul_add]
  gcongr
  all_goals first | exact entry_le .. | exact entry_sub_le_dist ..

protected lemma dist_inv : dist g⁻¹ h⁻¹ = dist g h := by
  have le (g h : G) : dist g⁻¹ h⁻¹ ≤ dist g h := by
    rw [SL2.dist_le_iff _ _ dist_nonneg]
    intro i j
    rw [SL2.val_inv, SL2.val_inv]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, of_apply, cons_val_zero,
        cons_val_one, ← neg_sub', abs_neg] <;>
      exact entry_sub_le_dist ..
  exact (le ..).antisymm (by simpa using le g⁻¹ h⁻¹)

scoped instance : MeasurableSpace G := borel G

scoped instance : BorelSpace G := ⟨rfl⟩

end OAI.NumberTheory.Transcendence.SL2
