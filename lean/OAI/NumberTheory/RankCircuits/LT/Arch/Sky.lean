module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Glow
public import OAI.NumberTheory.RankCircuits.LT.Arch.Gram

/-!
# Half-plane coordinates of the Glow kernel
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

open UpperHalfPlane
open scoped Manifold

def sky (g : GL2 ℝ) : ℍ := g.toGL • UpperHalfPlane.I

def flag (g : GL2 ℝ) : ℂ := letter g / (Real.sqrt ‖(det g : ℝ)‖ : ℂ)

lemma sky_eq {g : GL2 ℝ} (hg : g ∈ pos ℝ) :
    (sky g : ℂ) = (g.a * Complex.I + g.b) / letter g := by
  rw [sky, coe_smul_of_det_pos (by rw [det_toGL]; exact pos_real.mp hg)]
  rfl

def stair (z : ℍ) : GL2 ℝ := upper z.re * diagA (ray ℝ (Real.log z.im))

lemma continuous_stair : Continuous stair := continuous_upper.comp continuous_re |>.mul
  (continuous_diagA.comp (ray_continuous.comp (continuous_im.log fun z => z.im_pos.ne')))

lemma stair_pos (z : ℍ) : stair z ∈ pos ℝ :=
  pos_real.mpr (by simp [stair, val_real_ray, Real.exp_pos])

lemma sky_stair (z : ℍ) : sky (stair z) = z := by
  apply UpperHalfPlane.ext
  rw [sky_eq (stair_pos z)]
  simp [stair, letter, val_real_ray, Real.exp_log z.im_pos]
  rw [add_comm]
  exact Complex.re_add_im z

lemma sqrt_det_ne (g : GL2 ℝ) : (Real.sqrt ‖(det g : ℝ)‖ : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (det_norm_pos g)).ne'

lemma flag_cont : Continuous flag :=
  (by unfold letter; fun_prop : Continuous letter).div (by fun_prop) sqrt_det_ne

lemma sky_ne (z w : ℍ) : (w : ℂ) - conj (z : ℂ) ≠ 0 := by
  intro h
  have : w.im = -z.im := congrArg Complex.im (sub_eq_zero.mp h)
  linarith [w.im_pos,z.im_pos]

lemma spin_sky {g h : GL2 ℝ} (hg : g ∈ pos ℝ) (hh : h ∈ pos ℝ) :
    spin (g⁻¹ * h) * Complex.I =
      conj (flag g) * flag h * ((sky h : ℂ) - conj (sky g : ℂ)) := by
  let d (x : GL2 ℝ) := Real.sqrt ‖(det x : ℝ)‖
  have ed : (det g : ℝ) = d g ^ 2 := by
    rw [Real.sq_sqrt (det_norm_pos g).le, Real.norm_eq_abs, abs_of_pos (pos_real.mp hg)]
  rw [spin, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv,
    Real.sqrt_mul (by positivity), Real.sqrt_inv, flag, flag, sky_eq hg, sky_eq hh,
    map_div₀, map_div₀, Complex.conj_ofReal]
  simp only [show ∀ x : GL2 ℝ, Real.sqrt ‖(det x : ℝ)‖ = d x from fun _ => rfl, mul_a, mul_b, mul_c, mul_d,
    inv_a, inv_b, inv_c, inv_d, Units.val_inv_eq_inv_val]
  rw [ed]
  push_cast
  have : (d g : ℂ) ≠ 0 := sqrt_det_ne g
  have : (d h : ℂ) ≠ 0 := sqrt_det_ne h
  have := letter_ne h
  have : conj (letter g) ≠ 0 := by simp [letter_ne]
  field_simp
  apply Complex.ext <;> simp [letter] <;> ring

def beam (z w : ℍ) : ℂ := 2 * Complex.I / ((w : ℂ) - conj (z : ℂ))

lemma glow_sky {g h : GL2 ℝ} (hg : g ∈ pos ℝ) (hh : h ∈ pos ℝ) :
    conj (flag g) * flag h * glow (g⁻¹ * h) = beam (sky g) (sky h) := by
  have p := mul_mem (inv_mem hg) hh
  rw [glow, night_on p, beam, ← mul_div_assoc, div_eq_div_iff (spin_ne p) (sky_ne _ _)]
  linear_combination -2 * spin_sky hg hh

lemma beam_holo (N : ℂ) (z : ℍ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun w => N * beam z w) := by
  intro w
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  have t := UpperHalfPlane.mdifferentiableAt_iff.mp (mdifferentiable_coe w)
  exact (differentiableAt_const _).mul ((differentiableAt_const _).div
    (t.sub_const _) (sky_ne z (ofComplex w)))


lemma sky_cont : Continuous (fun g : pos ℝ => sky g) := by
  rw [isOpenEmbedding_coe.isInducing.continuous_iff]
  simp only [Function.comp_def, sky_eq (Subtype.prop _)]
  exact Continuous.div (by fun_prop) (by unfold letter; fun_prop) (fun _ => letter_ne _)

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X]

/-- Holomorphic realization of a stationary family satisfying
the convolution equations. -/
lemma rise (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (f : X → GL2 ℝ → ℂ) (cf : Continuous (Function.uncurry f))
    {C : ℝ} (bd : ∀ x g, ‖f x g‖ ≤ C)
    (stationary : ∀ g h,
      (∫ x, conj (f x g) * f x h ∂μ) =
      ∫ x, conj (f x 1) * f x (g⁻¹ * h) ∂μ)
    (center : ∀ x z g, f x (scalar (ray ℝ z) * g) = f x g)
    (right : ∀ x g (k : rots ℝ), f x (g * (k:GL2 ℝ)) = night.χ k * f x g)
    (eval : ∀ h x, night.out h (f x) = f x 1)
    (a : X) :
    ∃ F : ℍ → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧
      ∀ g : GL2 ℝ, 0 < (det g:ℝ) →
        f a g = (Real.sqrt (det g:ℝ) : ℂ) / letter g * F (sky g) := by
  have c (x) : Continuous (f x) := cf.comp (continuous_const.prodMk continuous_id)
  have cn : 0 ≤ C := (norm_nonneg _).trans (bd a 1)
  let W g := ∫ x, conj (f x 1) * f x g ∂μ
  let N := W 1
  have coefficient (g) (hg : g ∈ pos ℝ) : W g = N * glow g := by
    have d : Amp.Dominated μ (fun g x => conj (f x 1) * f x g) :=
      Amp.dominated_of_bound (((cf.comp (continuous_snd.prodMk continuous_const)).star).mul
        (cf.comp continuous_swap))
        (fun _ _ => ⟨C*C, fun _ _ _ => by
          rw [norm_mul,RCLike.norm_conj]
          exact mul_le_mul (bd _ _) (bd _ _) (norm_nonneg _) cn⟩)
    refine characterize d.continuous N (by intros; simp only [center]) ?_ ?_ ?_ hg
    · intro k x
      rw [← inv_inv (k:GL2 ℝ), ← stationary, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      have e : f y (k:GL2 ℝ)⁻¹ = night.χ k⁻¹ * f y 1 := by simpa using right y 1 k⁻¹
      dsimp only
      rw [e,map_mul,night.conj_χ,night.χ_inv,inv_inv,mul_assoc]
    · intro k x
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      dsimp only
      rw [right,mul_left_comm]
    · intro h
      rw [Amp.integral_swap _ d]
      exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [Amp.eval_left _ _ (c x),eval])

  let H x (g : pos ℝ) := flag g * f x g
  have flg := flag_cont.comp (continuous_subtype_val (p := fun x => x ∈ pos ℝ))
  have ch : Continuous (Function.uncurry H) := (flg.comp continuous_snd).mul
    (cf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  refine (Gram.holo μ sky_cont (continuous_stair.subtype_mk stair_pos) sky_stair ch ?bd ?cross a).elim ?_main
  case _main =>
    rintro F ⟨hF,e⟩
    refine ⟨F,hF,fun g gp => ?_⟩
    have e' : flag g * f a g = F (sky g) := e ⟨g,pos_real.mpr gp⟩
    rw [← e', ← abs_of_pos gp, ← Real.norm_eq_abs, flag]
    have := sqrt_det_ne g
    have := letter_ne g
    field_simp
  · intro k hk
    obtain ⟨B,b⟩ := hk.exists_bound_of_continuousOn flg.continuousOn
    refine ⟨|B| * C,fun x g hg => ?_⟩
    unfold H
    rw [norm_mul]
    exact mul_le_mul ((b g hg).trans (le_abs_self _)) (bd x g) (norm_nonneg _) (abs_nonneg _)
  · intro g
    refine ⟨_,beam_holo N (sky g),fun h => ?_⟩
    rw [← glow_sky g.2 h.2, mul_left_comm, ← coefficient _ (mul_mem (inv_mem g.2) h.2)]
    unfold W
    rw [← stationary, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by simp only [H,map_mul]; ring)

end Arch
end OAI.NumberTheory.RankCircuits.LT
