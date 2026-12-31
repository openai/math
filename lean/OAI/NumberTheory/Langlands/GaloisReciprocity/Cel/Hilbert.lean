module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Film
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Tiles

/-!
# Quadratic means of cell functions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands MeasureTheory.Langlands

open Reading ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate

variable {L : Lab}


open scoped InnerProductSpace

lemma dot_self (f : L.G → ℂ) : dot f f = sq f := by
  rw [dot, sq, ← integral_complex_ofReal]
  simp [ ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

namespace Frame

lemma int_dot (f g : Frame L) :
    Integrable (fun x => conj (f x) * g x) (haarProb L.G) :=
  ((star f).signal.mul g.signal).integrable

abbrev core : PreInnerProductSpace.Core ℂ (Frame L) where
  inner f g := dot f g
  conj_inner_symm f g := by
    change conj (dot _ _) = dot _ _
    simp [dot, ← integral_conj,mul_comm]
  re_inner_nonneg f := by
    change 0 ≤ (dot _ _).re
    rw [dot_self, Complex.ofReal_re]
    exact integral_nonneg fun _ => sq_nonneg _
  add_left f g h := by
    change dot _ _ = dot _ _ + dot _ _
    simp [dot, add_mul, integral_add (int_dot _ _) (int_dot _ _)]
  smul_left f g c := by
    change dot _ _ = conj c * dot _ _
    simp [dot, mul_assoc, integral_const_mul]

instance : SeminormedAddCommGroup (Frame L) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := core)

instance : InnerProductSpace ℂ (Frame L) :=
  InnerProductSpace.ofCore core

instance : NormedSpace ℝ (Frame L) where
  norm_smul_le c f := by simpa using (norm_smul_le (c : ℂ) f)

variable (f g : Frame L)

lemma inner_def : ⟪f,g⟫_ℂ = ∫ x, conj (f x) * g x ∂haarProb L.G := rfl

lemma sq_eq : sq f = ‖f‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  change _ = (dot f f).re
  rw [dot_self, Complex.ofReal_re]

lemma norm_square : ‖f‖^2 = ∫ x, ‖f x‖^2 ∂haarProb L.G := (sq_eq f).symm

lemma int_sq : Integrable (fun x => ‖f x‖^2) (haarProb L.G) :=
  (f.signal.norm.map (g := (·^2)) (by fun_prop) (by simp)).integrable

lemma norm_pos_imp (h : Continuous f) (hn : f ≠ 0) : 0 < ‖f‖ := by
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := not_forall.mp (fun e => hn (DFunLike.ext _ _ e))
  have : 0 < ‖f‖^2 := by
    rw [norm_square]
    exact integral_pos_of_integrable_nonneg_nonzero (h.norm.pow _) (int_sq f)
      (fun _ => sq_nonneg _) (x := x) (by simpa using hx)
  exact lt_of_le_of_ne (norm_nonneg _) (by intro e; simp [← e] at this)

lemma norm_le {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  apply le_of_sq_le_sq _ ((norm_nonneg _).trans (h 1))
  rw [norm_square]
  simpa using integral_mono f.int_sq (integrable_const (C ^ 2)) (fun x =>
    sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (h x)) |>.mpr (h x))

lemma norm_apply_mul (x) : ‖(f * g) x‖ ≤ ‖f‖ * ‖g‖ := by
  rw [Frame.coe_mul, fuse, mulConv_apply]
  refine (norm_integral_le_integral_norm ..).trans ?_
  simp only [norm_mul]
  have hs : IsSignal (fun y : L.G => g (y⁻¹ * x)) :=
    g.signal.comp (φ := fun y => y⁻¹ * x) (by fun_prop) (HasCompactSupport.of_compactSpace _)
  refine (integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    f.signal.memLp hs.memLp).trans ?_
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  norm_cast
  rw [integral_inv_eq_self (fun y => ‖g (y*x)‖^2),
    integral_mul_right_eq_self (fun y => ‖g y‖^2)]
  simp [← norm_square]

instance : NonUnitalSeminormedRing (Frame L) where
  dist_eq := SeminormedAddGroup.dist_eq
  norm_mul_le f g := norm_le _ (norm_apply_mul f g)

instance : NormedStarGroup (Frame L) where
  norm_star_le f := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp [norm_square]

end Frame

lemma Lab.raw_inv {x y} (h : L.raw x = L.raw y) : L.raw x⁻¹ = L.raw y⁻¹ := by
  induction x using Lab.byAdmission with
  | yes a =>
    induction y using Lab.byAdmission with
    | yes b =>
      change L.raw (a⁻¹ : L.A) = L.raw (b⁻¹ : L.A)
      rw [Lab.raw_coe, Lab.raw_coe]
      simpa using h
    | no y hy => simp [Lab.raw_of_notMem hy] at h
  | no x hx =>
    induction y using Lab.byAdmission with
    | yes b => simp [Lab.raw_of_notMem hx] at h
    | no y hy => rw [Lab.raw_of_notMem (by simpa using hx), Lab.raw_of_notMem (by simpa using hy)]

namespace Frame

variable (f g : Frame L)

def rev : Frame L :=
  Reading.mk (fun x => conj (f x⁻¹))
    ((star f).signal.comp measurable_inv (HasCompactSupport.of_compactSpace _))
    fun _ _ h => congrArg _ (f.same (Lab.raw_inv h))

lemma rev_apply (x) : rev f x = conj (f x⁻¹) := rfl

@[simp] lemma rev_rev : rev (rev f) = f := by ext; simp [rev_apply]

lemma rev_mul : rev (f * g) = rev g * rev f := by
  ext x
  rw [rev_apply, Frame.coe_mul, Frame.coe_mul, fuse, mulConv_inv, mulConv_apply,
    ← integral_conj, fuse, mulConv_apply]
  simp [rev_apply]

@[simp] lemma norm_rev : ‖rev f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [norm_square, rev_apply, integral_inv_eq_self (fun x => ‖f x‖^2)]

lemma rev_inner : (rev f * g) 1 = ⟪f,g⟫_ℂ := by
  rw [Frame.coe_mul, fuse, mulConv_eq_swap, inner_def]
  simp [rev_apply]

lemma adjoint (h : Frame L) :
    ⟪f, h * g⟫_ℂ = ⟪rev h * f, g⟫_ℂ := by
  simp [← rev_inner, rev_mul, mul_assoc]

lemma contract :
    ‖f * g‖ ≤ ‖f‖ * ∫ x, ‖g x‖ ∂haarProb L.G := by
  rcases (norm_nonneg (f*g)).eq_or_lt with h|h
  · exact h.ge.trans (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))
  apply le_of_mul_le_mul_left _ h
  rw [← pow_two, norm_sq_eq_re_inner (𝕜 := ℂ), ← rev_inner,
    ← mul_assoc, ← mul_assoc]
  refine (Complex.re_le_norm _).trans ?_
  rw [Frame.coe_mul]
  apply norm_mulConv_le_left _ g.signal.integrable
  simpa using norm_apply_mul (rev (f*g)) f

end Frame

namespace Mode

variable (i : Mode L) (f g : Frame L)

@[simp] lemma rev_e : Frame.rev i.e = i.e := by
  ext x; simp [Frame.rev_apply, i.hermitian]

@[simp] lemma norm_e_sq : ‖i.e‖ ^ 2 = i.peak := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← Frame.rev_inner, rev_e, square, e_one]
  rfl

lemma adjoint : ⟪f, i.facet g⟫_ℂ = ⟪i.facet f, g⟫_ℂ := by
  simpa [facet_def, ← i.comm] using f.adjoint g i.e

lemma norm_facet : ‖i.facet f‖ ≤ ‖f‖ := by
  rcases (norm_nonneg (i.facet f)).eq_or_lt with h|h
  · exact h.ge.trans (norm_nonneg _)
  apply le_of_mul_le_mul_left _ h
  rw [← pow_two, norm_sq_eq_re_inner (𝕜 := ℂ), adjoint, idem]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm ..)

@[fun_prop] lemma continuous_facet_map : Continuous i.facet :=
  continuous_id.mul continuous_const

lemma eval_one : i.facet f 1 = ⟪i.e,f⟫_ℂ := by
  rw [← Frame.rev_inner, rev_e, i.comm]; rfl

end Mode

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
