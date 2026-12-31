module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Tests
public import OAI.NumberTheory.Langlands.ED.Code.Star

/-!
# Directions and eventual amplitude
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open ED hiding axis
open Reactor ED.Code Matrix Filter

/-- Width matrix defining the two-parameter geometry of one reactor. -/
def frame (N : ℤ) : Mat := !![N, 0; 0, -N]

lemma frame_symm (N) : (frame N).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame]

lemma frame_size (σ) (n) : (-(frame (signed σ n)).det).toNat = n ^ 2 := by
  have e : -(frame (signed σ n)).det = ↑(n ^ 2 : ℕ) := by
    cases σ <;> simp [frame, signed, sgn, pow_two]
  rw [e, Int.toNat_natCast]

variable (σ j k : Bool)

lemma plus_perp :
    (plusDir σ j 0 : ℝ) * plusVec σ j 0 + (plusDir σ j 1 : ℝ) * plusVec σ j 1 = 0 := by
  cases σ <;> cases j <;>
    norm_num [plusDir, plusVec, u, v, axis, sgn, hi]

lemma minus_perp :
    (minusDir σ k 0 : ℝ) * minusVec σ k 0 + (minusDir σ k 1 : ℝ) * minusVec σ k 1 = 0 := by
  cases σ <;> cases k <;>
    norm_num [minusDir, minusVec, u, v, axis, sgn, lo]

private lemma prim_pos : Primitive (plusDir σ j) := by
  refine ⟨if σ then ![-1, sgn j] else ![-sgn j, 1], ?_⟩
  cases σ <;> cases j <;>
    norm_num [plusDir, axis, sgn, det₂, turn, dotProduct, Fin.sum_univ_two]

private lemma prim_neg : Primitive (minusDir σ k) := by
  refine ⟨if σ then ![1, -sgn k] else ![sgn k, -1], ?_⟩
  cases σ <;> cases k <;>
    norm_num [minusDir, axis, sgn, det₂, turn, dotProduct, Fin.sum_univ_two]

private lemma skew : det₂ (plusDir σ j) (minusDir σ k) ≠ 0 := by
  cases σ <;> cases j <;> cases k <;>
    norm_num [plusDir, minusDir, axis, sgn, det₂, turn, dotProduct, Fin.sum_univ_two]

private lemma deg_pos (n) :
    deg (frame (signed σ n)) (plusDir σ j) = 2001 * n := by
  cases σ <;> cases j <;>
    simp [deg, frame, plusDir, axis, signed, sgn, mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

private lemma deg_neg' (n) :
    deg (frame (signed σ n)) (minusDir σ k) = -1999 * n := by
  cases σ <;> cases k <;>
    simp [deg, frame, minusDir, axis, signed, sgn, mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

private lemma gtCast (z : ℤ) : ∀ᶠ n : ℕ in atTop, z < n :=
  tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop z)

private lemma eventuallyPair (M : Mat) :
    ∀ᶠ n in atTop, AmplePair (frame (signed σ n) + M) (plusDir σ j) (minusDir σ k) := by
  let d := det₂ (plusDir σ j) (minusDir σ k)
  filter_upwards [gtCast (d^2 - deg M (plusDir σ j)), gtCast (d^2 + deg M (minusDir σ k))]
    with n h k'
  unfold d at h k'
  refine ⟨prim_pos .., prim_neg .., skew σ j k, ?_, ?_⟩
  · rw [deg_add, deg_pos]
    omega
  · rw [deg_neg, deg_add, deg_neg']
    omega

private lemma eventuallyNeg {M : Mat} (sy : M.IsSymm) :
    ∀ᶠ n in atTop, (frame (signed σ n) + M).det < 0 := by
  filter_upwards [gtCast (M 0 0), gtCast (-M 0 0), gtCast (M 1 1), gtCast (-M 1 1)] with n
  intro a b c d
  rw [det_fin_two]
  apply sub_neg.mpr
  apply lt_of_lt_of_le (b := 0)
  · cases σ <;> simp [frame, signed, sgn]
    · exact mul_neg_of_pos_of_neg (by omega) (by omega)
    · exact mul_neg_of_neg_of_pos (by omega) (by omega)
  · simp [frame, sy.apply 1 0]
    exact mul_self_nonneg _

lemma eventuallyAmple {M : Mat} (sy : M.IsSymm) :
    ∀ᶠ n in atTop, Ample (frame (signed σ n) + M) (plusDir σ) (minusDir σ) := by
  filter_upwards [eventuallyNeg σ sy,
      eventually_all.mpr fun j ↦ eventually_all.mpr fun k ↦ eventuallyPair σ j k M] with n a b
  exact ⟨(frame_symm _).add sy, a, b⟩

variable [Division] [TorsionData] [Phases] [ConfigLaw]

lemma eventuallyConfig {Λ : Type} [Finite Λ] (M : Λ → Mat) (symm : ∀ l, (M l).IsSymm) :
    ∀ᶠ n in atTop,
      ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (c : Config I J),
        (∀ j, (c.pos j).dir = plusDir σ j) ∧ (∀ k, (c.neg k).dir = minusDir σ k) ∧
        c.OK (frame (signed σ n)) ∧ (∀ l, c.OK (frame (signed σ n) + M l)) := by
  filter_upwards [eventuallyAmple σ (M := 0) (by simp [Matrix.IsSymm]),
    eventually_all.mpr fun l ↦ eventuallyAmple σ (symm l)] with n a b
  rw [add_zero] at a
  let B := frame (signed σ n)
  let D := insert B (Set.range fun l ↦ B + M l)
  have fd : D.Finite := (Set.finite_range _).insert _
  have am : ∀ C ∈ D, Ample C (plusDir σ) (minusDir σ) := by
    rintro C (rfl|⟨l, rfl⟩)
    · exact a
    · exact b l
  obtain ⟨u, h⟩ := ConfigLaw.get fd am
  obtain ⟨v, h'⟩ := h (Fin u) (by simp)
  obtain ⟨c, e, f, ok⟩ := h' (Fin v) (by simp)
  exact ⟨_, _, _, _, c, e, f, ok B (Or.inl rfl), fun l ↦ ok _ (Or.inr ⟨l, rfl⟩)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull
