module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.AngleProof.Frame
import OAI.NumberTheory.Langlands.SU2.Casimir
import OAI.NumberTheory.Langlands.UDual.Schur

/-!
# Scale fixed by the angular identity
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.LocalLaw.AngleProof
open scoped RealInnerProductSpace
open LieAlg

variable {G : Type} [Group G] [TopologicalSpace G]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def Clifford (J : LieAlg G →ₗ[ℝ] (V →L[ℝ] V)) :=
  ∀ x, ∃ t : ℝ, J x * J x = t • 1

namespace Frame

private theorem quaternion {R : Type*} [Ring R] [Algebra ℝ R] (A : Fin 3 → R)
    (hne : ∃ i, A i ≠ 0)
    (cyc : ∀ i, (2:ℝ) • A i = A (i+1) * A (i+2) - A (i+2) * A (i+1))
    (sq : ∀ i, ∃ t : ℝ, A i * A i = t • 1) :
    (∀ i, A i * A i = -1) ∧
    ∀ i, A i * A (i+1) = -(A (i+1) * A i) := by
  have nz i : A i ≠ 0 := by
    intro h
    obtain ⟨j,hj⟩ := hne
    have hm : (2:ℝ) • A j ≠ 0 := smul_ne_zero (by norm_num) hj
    apply hm
    rcases cases_rot i j with rfl|rfl|rfl
    · rw [h, smul_zero]
    · rw [cyc, rot2, h]; simp
    · rw [cyc, rot3, h]; simp
  have anti i : A i * A (i+1) = -(A (i+1) * A i) := by
    obtain ⟨t,ht⟩ := sq (i+1)
    apply smul_right_injective _ (show (2:ℝ) ≠ 0 by norm_num)
    dsimp only
    rw [smul_neg, ← mul_smul_comm _ (A (i+1)) (A i), ← smul_mul_assoc, cyc]
    rw [sub_mul, mul_sub, mul_assoc (A (i+2)), ht,
      ← mul_assoc (A (i+1)) (A (i+1)), ht]

    rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
      mul_assoc (A (i+1)), neg_sub]
  have mul i : A i * A (i+1) = A (i+2) := by
    apply smul_right_injective _ (show (2:ℝ) ≠ 0 by norm_num)
    dsimp only
    rw [cyc, rot3, rot4, ← neg_eq_iff_eq_neg.mpr (anti i), sub_neg_eq_add, two_smul ℝ]
  refine ⟨?_, anti⟩
  intro i
  obtain ⟨t,ht⟩ := sq i
  have h : A i * A (i+2) = -A (i+1) := by
    have := anti (i+2)
    rw [mul, rot3, rot4] at this
    exact (neg_eq_iff_eq_neg.mpr this).symm
  rw [← mul, ← mul_assoc, ht, smul_mul_assoc, one_mul] at h
  have h' : (t+1) • A (i+1) = 0 := by rw [add_smul, h, one_smul, neg_add_cancel]
  have he : t = -1 := eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h').resolve_right (nz _))
  rw [ht, he, neg_one_smul]

variable [IsCompactLie G] {J : LieAlg G →ₗ[ℝ] (V →L[ℝ] V)}
  {κ : Type} [Fintype κ] (F : Frame J κ)
  (h : Angular J) (hne : J ≠ 0) (hc : Clifford J)

include h hne hc

local notation "E" i:max => F.b (Sum.inl i)

private theorem gram (i j : Fin 3) (v : V) :
    F.c^2 * ⟪J (E i) v, J (E j) v⟫ = if i=j then ‖v‖^2 else 0 := by
  let A r := J (F.c • E r)
  have nz : ∃ r, A r ≠ 0 := by
    obtain ⟨r,hr⟩ := F.some_ne hne
    use r
    unfold A; rw [map_smul]
    exact smul_ne_zero (F.c_ne h hne) hr
  have cyc r : (2:ℝ) • A r = A (r+1) * A (r+2) - A (r+2) * A (r+1) := by
    simp only [A,map_smul]
    rw [smul_comm, F.frame_bracket h, D]
    simp only [smul_mul_assoc, mul_smul_comm, smul_sub]
  obtain ⟨sq,anti⟩ := quaternion A nz cyc (fun _ => hc _)
  have step r s : ⟪A r v, A s v⟫ = -⟪v,(A r * A s) v⟫ := h.skew ..
  have eq : F.c^2 * ⟪J (E i) v, J (E j) v⟫ = ⟪A i v, A j v⟫ := by
    simp [A, real_inner_smul_left, real_inner_smul_right, pow_two, mul_assoc]
  rw [eq]
  split
  · subst j
    rw [step, sq]
    simp
  next hn =>
    have ha : A i * A j = -(A j * A i) := by
      rcases cases_rot i j with rfl|rfl|rfl
      · contradiction
      · exact anti i
      · have := anti (i+2)
        rw [rot3] at this
        exact (neg_eq_iff_eq_neg.mpr this).symm
    have h1 := step i j
    rw [ha, neg_apply, inner_neg_right] at h1
    have h2 := step j i
    rw [real_inner_comm] at h2
    linarith

theorem exponent [Nontrivial V] (q : SU2 →ₜ* G) (hq : F.Integrates q)
    (hs : Function.Surjective q) (X : UDual G) (d : ℝ) (hd : 0 ≤ d)
    (hx : SquareLaw J X d) : d = (X.dim - 1 : ℝ) / 2 := by
  obtain ⟨v,hv⟩ : ∃ v : V, ‖v‖ = 1 := by
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    exact ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv]⟩
  have elem (i j : Fin 3) :
      ⟪J (E i) v, J (E j) v⟫ • (X.diff (E i) * X.diff (E j)).trace =
        if j=i then -(X.dim * ((X.dim:ℂ)^2 - 1)) / 3 / 4 else 0 := by
    have g := F.gram h hne hc i j v
    split
    · subst j
      have w := SU2.trace_axis (SU2.re_tri i) q hs X
      dsimp only at w
      rw [hq, map_smul, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul] at w
      rw [ite_eq_left rfl, hv, one_pow] at g
      rw [← w, show ⟪_,_⟫ = 1 / F.c^2 from
        (eq_div_iff (pow_ne_zero _ (F.c_ne h hne))).mpr ((mul_comm ..).trans g)]
      simp only [Complex.real_smul]
      push_cast
      ring
    next hji =>
      rw [ite_eq_right (Ne.symm hji)] at g
      rw [((mul_eq_zero.mp g).resolve_left (pow_ne_zero _ (F.c_ne h hne))), zero_smul]
  have tr := congrArg Matrix.trace (hx F.b v)
  simp [Matrix.trace_sum, Matrix.trace_smul, Fintype.sum_sum_type, F.extra_zero,
    hv, elem] at tr
  have tr' : 3 * (-(X.dim * ((X.dim:ℝ)^2 - 1)) / 3 / 4) =
      -(d * (d+1) * X.dim) := by
    apply Complex.ofReal_injective
    push_cast
    exact tr
  have p : (0:ℝ) < X.dim := by exact_mod_cast X.dim_pos
  have : (X.dim * (d + (X.dim+1)/2)) * (d - (X.dim - 1 : ℝ)/2) = 0 := by
    linear_combination tr'
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by positivity))

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.AngleProof.Frame
