module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.Cloud
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Sign average of square fees

Compute the fourth moment of a Rademacher sum of vectors via one-bit flips.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gram

open Filter Set MeasureTheory

namespace Signs

open scoped RealInnerProductSpace BigOperators

variable {I : Type}

def ε (b : I → Bool) : I → ℤ :=
  fun i => if b i then 1 else -1

theorem valid (b : I → Bool) (i) : ε b i = 1 ∨ ε b i = -1 := by
  simp [ε]

private theorem sq_one (b : I → Bool) (i) : (ε b i : ℝ)^2 = 1 := by
  rcases valid b i with h|h <;> rw [h] <;> norm_num

variable [DecidableEq I]

private def flip (i : I) (b : I → Bool) : I → Bool :=
  Function.update b i (!(b i))

private theorem inv (i : I) : Function.Involutive (flip i) := by
  intro
  simp [flip]

private theorem eps_flip (i : I) (b : I → Bool) :
    (ε (flip i b) i : ℝ) = -(ε b i : ℝ) := by
  cases h : b i <;> simp [flip, ε, h]

variable [Fintype I] {d : ℕ}

private theorem cancel (i : I) (f : (I → Bool) → ℝ)
    (h : ∀ b, f b = -f (flip i b)) :
    𝔼 b, f b = 0 := by
  have := Fintype.expect_bijective (flip i) (inv i).bijective f (fun b => - f b) h
  rw [Finset.expect_neg_distrib] at this
  linarith

variable (v : I → V d)

private theorem mark_flip (i) (b) :
    mark v (ε (flip i b)) = mark v (ε b) - (2 * (ε b i : ℝ)) • v i := by
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, mark, mark, ← Finset.sum_sub_distrib, Fintype.sum_eq_single i]
  · rw [eps_flip, ← sub_smul]
    ring_nf
  · intro j hj
    simp [ε, flip, hj]

private theorem toggle (u : V d) (i) (b) :
    (ε (flip i b) i : ℝ) * ⟪u, mark v (ε (flip i b))⟫ =
      2 * ⟪u, v i⟫ - (ε b i : ℝ) * ⟪u, mark v (ε b)⟫ := by
  rw [eps_flip, mark_flip, inner_sub_right, real_inner_smul_right]
  linear_combination 2 * ⟪u, v i⟫ * (sq_one b i)

private theorem expect_bit (u : V d) (i) :
    𝔼 b, (ε b i : ℝ) * ⟪u, mark v (ε b)⟫ = ⟪u, v i⟫ := by
  apply sub_eq_zero.mp
  rw [← Fintype.expect_const (ι := I → Bool) ⟪u, v i⟫, ← Finset.expect_sub_distrib]
  exact cancel i _ (fun b => by rw [toggle]; ring)

private def row (i : I) (b) :=
  (ε b i : ℝ) * ⟪v i, mark v (ε b)⟫

omit [DecidableEq I] in
private theorem stamp_sum (b) : stamp v (ε b) = ∑ i, row v i b := by
  rw [stamp, ← real_inner_self_eq_norm_sq]
  nth_rw 1 [mark]
  simp_rw [sum_inner, real_inner_smul_left, row]

private theorem expect_row (i : I) : 𝔼 b, row v i b = ‖v i‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  exact expect_bit v (v i) i

theorem expect (v : I → V d) :
    𝔼 b, stamp v (ε b) = ∑ i, ‖v i‖^2 := by
  simp_rw [stamp_sum, Finset.expect_sum_comm, expect_row]

private theorem row_second (i : I) :
    𝔼 b, row v i b * row v i b = ∑ j, ⟪v i, v j⟫^2 := by
  have he (b) : row v i b * row v i b =
      ∑ j, ((ε b j : ℝ) * ⟪v i, mark v (ε b)⟫) * ⟪v i, v j⟫ := by
    unfold row
    rw [mul_mul_mul_comm, ← pow_two, sq_one, one_mul]
    nth_rw 1 [mark]
    simp_rw [inner_sum, real_inner_smul_right, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [he, Finset.expect_sum_comm, ← Finset.expect_mul, expect_bit, ← pow_two]

private theorem stamp_toggle (i : I) (b) :
    stamp v (ε (flip i b)) = stamp v (ε b) - 4 * row v i b + 4 * ‖v i‖^2 := by
  unfold stamp row
  rw [mark_flip, norm_sub_sq_real, real_inner_smul_right,
    real_inner_comm (mark v _), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow,
    sq_one]
  ring

private theorem cross (i : I) :
    𝔼 b, stamp v (ε b) * row v i b =
      (∑ j, ‖v j‖^2) * ‖v i‖^2 + 2 * ((∑ j, ⟪v i, v j⟫^2) - (‖v i‖^2)^2) := by
  let d := ‖v i‖^2
  have h : 𝔼 b, (stamp v (ε b) * row v i b - stamp v (ε b) * d -
      2 * (row v i b * row v i b - row v i b * d)) = 0 := by
    refine cancel i _ (fun b => ?_)
    have e : row v i (flip i b) = 2 * ‖v i‖^2 - row v i b := by
      unfold row
      rw [toggle, real_inner_self_eq_norm_sq]
    dsimp only [d]
    rw [stamp_toggle, e]
    ring
  rw [Finset.expect_sub_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
    Finset.expect_sub_distrib, row_second, ← Finset.expect_mul _ _ d,
    ← Finset.expect_mul _ _ d, expect_row, expect] at h
  dsimp [d] at h
  linear_combination h

theorem second :
    𝔼 b, stamp v (ε b)^2 =
      (∑ i, ‖v i‖^2)^2 + 2 * ((∑ i, ∑ j, ⟪v i, v j⟫^2) - ∑ i, (‖v i‖^2)^2) := by
  have he (b) : stamp v (ε b)^2 = ∑ i, stamp v (ε b) * row v i b := by
    rw [← Finset.mul_sum, ← stamp_sum, pow_two]
  simp_rw [he, Finset.expect_sum_comm, cross]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← pow_two]

end Signs

namespace Signs

open scoped RealInnerProductSpace BigOperators

variable {I : Type} [Fintype I]

/-- Support plane version of the eigenvalue trace bound. -/
private theorem trace_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v : I → E) (t : ℝ) :
    2*t*(∑ i, ‖v i‖^2) - Module.finrank ℝ E * t^2 ≤
      ∑ i, ∑ j, ⟪v i, v j⟫^2 := by
  let e := stdOrthonormalBasis ℝ E
  let s x := ∑ i, ⟪x, v i⟫ • v i
  have hs x y : ⟪s x, y⟫ = ∑ i, ⟪x, v i⟫ * ⟪v i, y⟫ := by
    simp [s, sum_inner, real_inner_smul_left]
  have adj x y : ⟪x, s y⟫ = ⟪s x, y⟫ := by
    rw [real_inner_comm, hs, hs]
    exact Finset.sum_congr rfl fun i _ => by
      rw [real_inner_comm y, real_inner_comm _ x, mul_comm]
  have tr : (∑ k, ⟪s (e k), e k⟫) = ∑ i, ‖v i‖^2 := by
    simp_rw [hs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← real_inner_self_eq_norm_sq, ← e.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hs2 : (∑ k, ⟪s (e k), s (e k)⟫) = ∑ i, ∑ j, ⟪v i, v j⟫^2 := by
    have aux k : ⟪s (e k), s (e k)⟫ =
        ∑ i, ⟪s (v i), e k⟫ * ⟪e k, v i⟫ := by
      rw [hs (e k)]
      exact Finset.sum_congr rfl fun i _ => by rw [adj, mul_comm]
    simp_rw [aux]
    rw [Finset.sum_comm]
    simp_rw [e.sum_inner_mul_inner, hs]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [real_inner_comm (v j), sq]
  have hle k : 2*t*⟪s (e k), e k⟫ - t^2 ≤ ⟪s (e k), s (e k)⟫ := by
    have h := sq_nonneg ‖s (e k) - t • e k‖
    rw [norm_sub_sq_real, norm_smul, e.norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, ← real_inner_self_eq_norm_sq] at h
    linarith only [h]
  have := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hle k)
  rwa [hs2, Finset.sum_sub_distrib, ← Finset.mul_sum, tr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

variable {d : ℕ}

theorem lower [DecidableEq I] (v : I → V d)
    (h : ∀ e : Fin d ↪ I, ¬ LinearIndependent ℝ (v ∘ e)) (m t : ℝ) :
    (2*m + 4*t)*(∑ i, stamp v (unit i)) - m^2 - 2*((d : ℝ)-1)*t^2 ≤
      (𝔼 b, stamp v (ε b)^2) + 2 * ∑ i, stamp v (unit i)^2 := by
  let S := Submodule.span ℝ (range v)
  have hdim : Module.finrank ℝ S < d := by
    obtain ⟨J,a,ha,hj,hli⟩ := exists_linearIndependent' ℝ v
    let := Fintype.ofInjective a ha
    unfold S
    rw [← hj, finrank_span_eq_card hli]
    by_contra! hle
    let e : Fin d ↪ J := (Fin.castLEEmb hle).trans (Fintype.equivFin J).symm.toEmbedding
    exact h (e.trans ⟨a,ha⟩) (hli.comp e e.injective)
  have hd : (Module.finrank ℝ S : ℝ) ≤ (d : ℝ)-1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast hdim
  have tb : 2*t*(∑ i, ‖v i‖^2) - Module.finrank ℝ S * t^2 ≤
      ∑ i, ∑ j, ⟪v i, v j⟫^2 :=
    trace_bound (fun i => (⟨v i, Submodule.subset_span (mem_range_self i)⟩ : S)) t
  rw [second]
  simp only [stamp, mark_unit]
  linarith only [tb, mul_le_mul_of_nonneg_right hd (sq_nonneg t),
    sq_nonneg ((∑ i, ‖v i‖^2) - m)]

end Signs

end OAI.NumberTheory.Langlands.FundamentalCurve.Gram
