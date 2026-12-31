module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn.Setup
public import Mathlib.Analysis.InnerProductSpace.PiL2
import OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn.Spectrum

/-!
# Sharpness of the arc bound

A one-marker-coordinate model in Euclidean space.
Use cosine and sine coordinates corresponding to the
two phases. This is just inner-product data (no Gaussian
realization needed for the standalone inequalities).
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped ComplexConjugate InnerProductSpace Real

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn

namespace Sharp

abbrev V := EuclideanSpace ℂ (Fin 2)
abbrev W := EuclideanSpace ℂ (Fin 5)

def m (ε : ℝ) : Multiset Circle := Circle.exp ε ::ₘ Circle.exp (-ε) ::ₘ 0

def z (a : ℝ) : V := !₂[(Circle.exp a : ℂ), (Circle.exp (-a) : ℂ)]
def Z (ε : ℝ) (j : ℤ) : V := z (j * ε)

private lemma gram_z (a b : ℝ) : ⟪z a, z b⟫_ℂ = 2 * Real.cos (b - a) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply]
  change (Circle.exp b : ℂ) * conj (Circle.exp a : ℂ) +
      (Circle.exp (-b) : ℂ) * conj (Circle.exp (-a) : ℂ) = _
  simp_rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← div_eq_mul_inv, ← Circle.exp_sub]
  rw [show -b - -a = -(b - a) by ring, Circle.exp_neg, Circle.coe_inv_eq_conj,
      Complex.add_conj, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  push_cast
  rfl

private lemma norm_z (a : ℝ) : ‖z a‖ ^ 2 = 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), gram_z]
  simp

theorem score (ε : ℝ) : Score (m ε) (Z ε) := by
  refine ⟨fun j => norm_z _, ?_⟩
  let w : Fin 2 → Circle := ![Circle.exp ε, Circle.exp (-ε)]
  let A : Fin 2 → V := ![!₂[1, 0], !₂[0, 1]]
  refine kills_of_expansion Finset.univ w A _ ?_ _ ?_
  · intro j
    rw [Fin.sum_univ_two]
    ext i : 1
    fin_cases i <;> simp [Z, z, w, A, ← mul_neg, -Circle.coe_exp]
  · intro i _
    apply poly_root
    fin_cases i <;> simp [w, m]

/-- Real coordinates for flags, scores and marker. For the flag take
`s=exp(ia)` (the first two complex coordinates encode a rank-one
projector); the score and marker parameters are `t,p`. -/
def vec (a : ℝ) (s t p : ℂ) : W :=
  !₂[Real.cos a • s, Real.sin a • s, Real.cos a • t, Real.sin a • t, p]

private lemma gram (a b : ℝ) (s t p s' t' p' : ℂ) :
    ⟪vec a s t p, vec b s' t' p'⟫_ℝ =
      Real.cos (b - a) * (⟪s, s'⟫_ℝ + ⟪t, t'⟫_ℝ) + ⟪p, p'⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_five, Real.cos_sub]
  change ⟪Real.cos a • s, Real.cos b • s'⟫_ℝ + ⟪Real.sin a • s, Real.sin b • s'⟫_ℝ +
    ⟪Real.cos a • t, Real.cos b • t'⟫_ℝ + ⟪Real.sin a • t, Real.sin b • t'⟫_ℝ +
    ⟪p, p'⟫_ℝ = _
  simp only [real_inner_smul_left, real_inner_smul_right]
  ring

private lemma vec_add (a : ℝ) (s t p s' t' p' : ℂ) :
    vec a s t p + vec a s' t' p' = vec a (s + s') (t + t') (p + p') := by
  ext i : 1
  fin_cases i <;> simp [vec, smul_add]

private lemma vec_smul (a r : ℝ) (s t p : ℂ) :
    r • vec a s t p = vec a (r • s) (r • t) (r • p) := by
  ext i : 1
  fin_cases i <;> simp [vec, -Complex.real_smul, smul_comm r]

def U (a : ℝ) : W := vec a (Circle.exp a) 0 0
def M : W := vec 0 0 0 1
def x (a : ℝ) : ℂ →ₗ[ℝ] W where
  toFun t := vec a 0 t 0
  map_add' t u := by rw [vec_add, add_zero]
  map_smul' r t := by rw [vec_smul, smul_zero]; rfl

theorem marker (a : ℝ) : M = vec a 0 0 1 := by simp [M, vec]

theorem x_apply (a : ℝ) (t : ℂ) : x a t = vec a 0 t 0 := rfl

private lemma phase (a b : ℝ) :
    ⟪(Circle.exp a : ℂ), (Circle.exp b : ℂ)⟫_ℝ = Real.cos (b - a) := by
  change ((Circle.exp b : ℂ) * conj (Circle.exp a : ℂ)).re = _
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← div_eq_mul_inv,
    ← Circle.exp_sub, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem gram_u (a b : ℝ) : ⟪U a, U b⟫_ℝ = Real.cos (b - a) ^ 2 := by
  rw [U, U, gram, phase, inner_zero_left, add_zero, add_zero, sq]

private lemma norm_u (a : ℝ) : ‖U a‖ = 1 := by
  have h := gram_u a a
  rw [real_inner_self_eq_norm_sq, sub_self, Real.cos_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h

theorem gram_x (a b : ℝ) (t u : ℂ) :
    ⟪x a t, x b u⟫_ℝ = Real.cos (b - a) * ⟪t, u⟫_ℝ := by
  rw [x_apply, x_apply, gram, inner_zero_left, add_zero, zero_add]

private lemma beam_eq (a : ℝ) (t : ℂ) :
    beam (U a) M (x a) t = vec a (Circle.exp a) (√2 • t) (‖t‖ ^ 2 • 1) := by
  rw [beam, marker a, x_apply, U, vec_smul, vec_smul, vec_add, vec_add]
  simp only [smul_zero, zero_add, add_zero]

private lemma beam_num (t u : ℂ) (c : ℝ) :
    0 ≤ c * (c + √2 * (√2 * ⟪t, u⟫_ℝ)) + ‖t‖ ^ 2 * (‖u‖ ^ 2 * 1) := by
  rw [← mul_assoc (√2), Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h : ⟪t, u⟫_ℝ ^ 2 ≤ (‖t‖ * ‖u‖) ^ 2 :=
    sq_le_sq.mpr ((abs_real_inner_le_norm _ _).trans (le_abs_self _))
  linear_combination h + sq_nonneg (c + ⟪t, u⟫_ℝ)

theorem pair (a b : ℝ) : Pair (z a) (z b) (U a) (U b) M (x a) (x b) where
  norm_left := norm_u a
  norm_right := norm_u b
  norm_marker := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, M, gram]
    simp
  orth_left := by rw [M, U, gram]; simp
  orth_right := by rw [M, U, gram]; simp
  cross_re := by
    rw [gram_z, gram_x, gram_x, Complex.mul_re, Complex.ofReal_re]
    simp
    ring
  cross_im := by
    rw [gram_z, gram_x, gram_x, Complex.mul_im, Complex.ofReal_im]
    simp
  nonneg t u := by
    rw [beam_eq, beam_eq, gram, phase, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_one, one_pow]
    exact beam_num ..

theorem arc {ε : ℝ} (h : 0 ≤ ε) : OnArc (m ε) 1 1 ε := by
  intro w hw
  simp [m] at hw
  rcases hw with rfl | rfl
  · exact ⟨ε, by simp [abs_of_nonneg h], by simp⟩
  · exact ⟨-ε, by simp [abs_of_nonneg h], by simp⟩

/-- Taking `a=j*ε` realizes equality at a unit step with phase 1
for every arc radius in the theorem. -/
theorem example_bounds (ε : ℝ) (h : 0 ≤ ε) :
    Score (m ε) (Z ε) ∧ OnArc (m ε) 1 1 ε ∧
    (∀ i j, Pair (Z ε i) (Z ε j) (U (i * ε)) (U (j * ε)) M (x (i * ε)) (x (j * ε))) ∧
    ‖Z ε 1 - Z ε 0‖ ^ 2 = 4 * (1 - Real.cos ε) ∧
    ‖U ε - U 0‖ ^ 2 = 2 * Real.sin ε ^ 2 := by
  refine ⟨score ε, arc h, fun i j => pair _ _, ?_, ?_⟩
  · rw [Z, Z, Int.cast_one, Int.cast_zero, one_mul, zero_mul, norm_sub_rev,
      norm_sub_sq (𝕜 := ℂ), norm_z, norm_z, gram_z, sub_zero, RCLike.re_to_complex,
      Complex.mul_re, Complex.ofReal_re]
    norm_num
    ring
  · rw [norm_sub_rev, norm_sub_sq_real, norm_u, norm_u, gram_u, sub_zero]
    linarith [Real.sin_sq_add_cos_sq ε]

end Sharp

namespace Endpoint

/-- The sequence at line 1891 up to constant scale
(here specified via residues). -/
def Z (j : ℤ) : ℂ :=
  if (j + 1) % 4 < 2 then 1 + .I else -(1 + .I)

private lemma norm_z (j : ℤ) : ‖Z j‖ ^ 2 = 2 := by
  unfold Z
  split
  · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num
  · rw [norm_neg, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num

private lemma step (j : ℤ) : Z (j + 1 + 1) = -Z j := by
  unfold Z
  split_ifs <;> first | rfl | exact (neg_neg _).symm | omega

theorem score : Score (Sharp.m (π / 2)) Z := by
  refine ⟨norm_z, ?_⟩
  rw [Sharp.m, kills_cons, kills_cons, kills_nil]
  have hi : (Circle.exp (π / 2) : ℂ) = Complex.I := by
    apply Complex.ext
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two]; rfl
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two]; rfl
  funext j
  rw [step, Circle.exp_neg, Circle.coe_inv_eq_conj, hi, Complex.conj_I]
  simp only [Pi.zero_apply, smul_eq_mul]
  linear_combination -Z j * Complex.I_sq

/-- Recurrence and constant norm alone don't give the arc score bound
at radius π/2. -/
theorem counterexample :
    Score (Sharp.m (π / 2)) Z ∧ OnArc (Sharp.m (π / 2)) 1 1 (π / 2) ∧
    4 * (1 - Real.cos (π / 2)) < ‖Z 1 - Z 0‖ ^ 2 := by
  refine ⟨score, Sharp.arc (by positivity), ?_⟩
  rw [Real.cos_pi_div_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  norm_num [Z]

end Endpoint

end OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn
