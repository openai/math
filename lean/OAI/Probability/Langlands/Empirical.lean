module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.MeanErgodic

/-!
# Empirical second moment allows spectral reconstruction

Suppose a sequence of vectors has empirical second moment tending to Q.
Then its Gram matrix already determines, up to orthogonal transformation, its projection
on any nonzero-eigenvalue finite-dimensional eigenspace of Q. Indeed read
entries of powers by recursion, then extract each projected Gram matrix by
a polynomial limit. Two spanning families with equal Gram are orthogonally
congruent. Includes the version with extra vectors to project.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace OAI.Probability.Langlands.GridSpectrum

open scoped RealInnerProductSpace
open InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def outer (x : H) : H →L[ℝ] H := rankOne ℝ x x

@[fun_prop] lemma continuous_outer : Continuous (outer (H:=H)) := by
  exact (rankOne ℝ).continuous.clm_apply continuous_id

def Empirical (Q : H →L[ℝ] H) (x : ℕ → H) : Prop :=
  Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, outer (x i)) atTop (𝓝 Q)

abbrev eig (Q : H →L[ℝ] H) (c : ℝ) := Module.End.eigenspace Q.toLinearMap c

namespace Empirical

variable {Q : H →L[ℝ] H} {c : ℝ}

/-- Scalar recursion for the layer through one more sample point. -/
private lemma coeff {x : ℕ → H} (hx : Empirical Q x) (u v : H) :
    Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, ⟪x i,v⟫ * ⟪u,x i⟫)
      atTop (𝓝 ⟪u,Q v⟫) := by
  have h : Continuous (fun T : H →L[ℝ] H ↦ ⟪u,T v⟫) := by fun_prop
  simpa only [Function.comp_def, smul_apply, sum_apply, outer, rankOne_apply,
    real_inner_smul_right, inner_sum] using (h.tendsto _).comp hx

private lemma sym {x : ℕ → H} (hx : Empirical Q x) (u v : H) :
    ⟪Q u,v⟫ = ⟪u,Q v⟫ := by
  rw [real_inner_comm v]
  refine tendsto_nhds_unique ?_ (hx.coeff u v)
  simpa only [real_inner_comm, mul_comm] using hx.coeff v u

lemma separates {x : ℕ → H} (hx : Empirical Q x) (hc : c ≠ 0) (v w : eig Q c)
    (e : ∀ i, ⟪x i,v.val⟫ = ⟪x i,w.val⟫) : v = w := by
  have q (v : eig Q c) : Q v.val = c • v.val := Module.End.mem_eigenspace_iff.mp v.property
  have h : Q v.val = Q w.val := ext_inner_left ℝ fun u ↦
    tendsto_nhds_unique (by simpa only [e] using hx.coeff u v.val) (hx.coeff u w.val)
  rw [q, q] at h
  exact Subtype.ext (smul_right_injective _ hc h)

/-- Extract an eigenspace entry from power entries. This uses the same scalar
coefficients for all pairs: in effect read the Cesàro averages of powers of
a fixed quadratic polynomial and take a limit. -/
private lemma entry [CompleteSpace H] (hs : ∀ u v, ⟪Q u,v⟫ = ⟪u,Q v⟫)
    (c : ℝ) [(eig Q c).HasOrthogonalProjection] {x y u v : H}
    (h : ∀ k : ℕ, ⟪x,(Q^k) u⟫ = ⟪y,(Q^k) v⟫) :
    ⟪x,(eig Q c).starProjection u⟫ = ⟪y,(eig Q c).starProjection v⟫ := by
  let D := Q - c • 1
  let a := (1 + ‖D‖)⁻¹
  have ha : 0 < a := by unfold a; positivity
  let S := a • D
  let T := 1 - S * S
  have se w : S w = a • (Q w - c • w) := rfl
  have te w : T w = w - S (S w) := rfl
  have sym w z : ⟪S w,z⟫ = ⟪w,S z⟫ := by
    rw [se, se, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, hs]
  have s : ‖S‖ ≤ 1 := by
    unfold S
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha,
      inv_mul_le_iff₀ (by positivity : 0 < 1 + ‖D‖)]
    linarith
  have t : ‖T‖ ≤ 1 := by
    refine T.opNorm_le_bound zero_le_one fun w ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), te,
      norm_sub_sq_real, ← sym, real_inner_self_eq_norm_sq]
    have z : ‖S (S w)‖ ≤ ‖S w‖ := by simpa using S.le_of_opNorm_le s (S w)
    linarith [pow_le_pow_left₀ (norm_nonneg _) z 2, sq_nonneg ‖S w‖]
  have fix : T.eqLocus 1 = eig Q c := by
    ext w
    change T w = w ↔ _
    have ss : S (S w) = 0 ↔ S w = 0 := by
      constructor
      · intro e
        exact inner_self_eq_zero (𝕜:=ℝ) |>.mp (by rw [sym,e,inner_zero_right])
      · intro e; rw [e,map_zero]
    rw [te, sub_eq_self, ss, se, smul_eq_zero_iff_right ha.ne', sub_eq_zero,
      Module.End.mem_eigenspace_iff]
    rfl
  rw! [← fix]
  -- Match entries along polynomial iterates.
  let R w z := ∀ k : ℕ, ⟪x,(Q^k) w⟫ = ⟪y,(Q^k) z⟫
  have step w z (e : R w z) : R (S w) (S z) := fun k ↦ by
    have hk := e (k+1)
    rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp] at hk
    simp only [se, map_smul, map_sub, real_inner_smul_right, inner_sub_right, hk, e k]
  have it (n : ℕ) : R (T^[n] u) (T^[n] v) := by
    induction n with
    | zero => exact h
    | succ n ih =>
      intro k
      simp only [Function.iterate_succ_apply', te, map_sub, inner_sub_right, ih k,
        step _ _ (step _ _ ih) k]
  have eq (n : ℕ) : ⟪x,T^[n] u⟫ = ⟪y,T^[n] v⟫ := by simpa using it n 0
  have lim := T.tendsto_birkhoffAverage_orthogonalProjection t
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_const_nhds.inner (lim u)) (tendsto_const_nhds.inner (lim v)) ?_
  exact Eventually.of_forall fun n ↦ by
    simp [birkhoffAverage, birkhoffSum, real_inner_smul_right, inner_sum, eq]

private lemma iso [FiniteDimensional ℝ H] {ι : Type*} {x y : ι → H}
    (x_sep : ∀ v w, (∀ i, ⟪x i,v⟫ = ⟪x i,w⟫) → v = w)
    (y_sep : ∀ v w, (∀ i, ⟪y i,v⟫ = ⟪y i,w⟫) → v = w)
    (e : ∀ i j, ⟪x i,x j⟫ = ⟪y i,y j⟫) :
    ∃ o : H ≃ₗᵢ[ℝ] H, ∀ i, o (x i) = y i := by
  let A (z : ι → H) := LinearMap.pi fun i ↦ innerₛₗ ℝ (z i)
  have h : Function.Injective (A y) := fun v w h ↦ y_sep v w (congrFun h)
  obtain ⟨B,b⟩ := (A y).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  let L := B ∘ₗ A x
  have sends i : L (x i) = y i := by
    have h' : A x (x i) = A y (y i) := funext fun _ ↦ e _ _
    rw [LinearMap.comp_apply, h', ← LinearMap.comp_apply, b]
    rfl
  have back i : L.adjoint (y i) = x i := x_sep _ _ fun j ↦ by
    rw [L.adjoint_inner_right, sends, e]
  have id v : L.adjoint (L v) = v := x_sep _ _ fun i ↦ by
    rw [L.adjoint_inner_right, sends, ← L.adjoint_inner_left, back]
  let g : H →ₗᵢ[ℝ] H := ⟨L,fun v ↦ by
    change ‖L v‖ = _
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← L.adjoint_inner_left, id, real_inner_self_eq_norm_sq]⟩
  exact ⟨LinearIsometryEquiv.ofSurjective g
    (LinearMap.surjective_of_injective (f:=L) g.injective), sends⟩

theorem match_projects [CompleteSpace H] {ι : Type*} {x y : ι → H} {r : ℕ → ι}
    (hx : Empirical Q (x ∘ r)) (hy : Empirical Q (y ∘ r)) (hc : c ≠ 0)
    (e : ∀ i j, ⟪x i,x j⟫ = ⟪y i,y j⟫) [FiniteDimensional ℝ (eig Q c)] :
    ∃ o : eig Q c ≃ₗᵢ[ℝ] eig Q c,
      ∀ i, o ((eig Q c).orthogonalProjectionOnto (x i)) =
        (eig Q c).orthogonalProjectionOnto (y i) := by
  -- Read all power entries by the empirical recursion.
  have walk (n : ℕ) (i j) : ⟪x i,(Q^n) (x j)⟫ = ⟪y i,(Q^n) (y j)⟫ := by
    induction n generalizing i with
    | zero => simpa using e i j
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      refine tendsto_nhds_unique ?_ (hy.coeff _ _)
      simpa only [Function.comp_apply, ih, e] using hx.coeff (x i) ((Q^n) (x j))
  refine iso ?_ ?_ fun i j ↦ ?_
  · intro v w h
    exact hx.separates hc v w fun n ↦ by
      simpa only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
        Function.comp_apply] using h (r n)
  · intro v w h
    exact hy.separates hc v w fun n ↦ by
      simpa only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
        Function.comp_apply] using h (r n)
  · rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    exact entry hx.sym c fun n ↦ walk n i j

end Empirical
end OAI.Probability.Langlands.GridSpectrum
