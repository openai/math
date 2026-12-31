module

public import OAI.NumberTheory.Langlands.PerfectoidBasic

import OAI.NumberTheory.Langlands.Tilt.Promote

/-!
# Promoting approximate compatible roots; estimates for tilt coordinates
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Tilt

open Filter Topology IsUltrametricDist ArithmeticGeometry.Langlands.PadicAlg
variable {p : ℕ} [Fact p.Prime]
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]

@[expose] public section

lemma norm_val_add_sub_pow_le (x y : Tilt p A) (n k : ℕ) :
    ‖(x+y).val n - (x.val (n+k) + y.val (n+k)) ^ p ^ k‖ ≤
      (p : ℝ)⁻¹ ^ (k+1) * max ‖x.val n‖ ‖y.val n‖ := by
  refine estimate_of_approx (r := fun m => max ‖x.val m‖ ‖y.val m‖)
    (u := fun m => x.val m + y.val m) ?_
    (fun _ => norm_add_le_max _ _) (norm_val_add_sub_le x y) n k
  intro m
  rw [← val_pow_p x m, ← val_pow_p y m, norm_pow_eq, norm_pow_eq]
  rcases le_total ‖x.val (m+1)‖ ‖y.val (m+1)‖ with h|h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h p)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h p)]

lemma uniformContinuousOn_sharp (M : ℝ) :
    UniformContinuousOn (sharp : Tilt p A → A) {x | ‖x‖ ≤ M} :=
  uniformContinuousOn_val M 0

lemma norm_val_le_one_iff (x : Tilt p A) (n : ℕ) :
    ‖x.val n‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [← norm_val_zero, ← val_pow_p_pow x n 0, zero_add, norm_pow_eq]
  simpa using (pow_le_pow_iff_left₀ (norm_nonneg (x.val n)) zero_le_one
    (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).symm

/-- Integral coordinate. -/
def valInt (x : unitBall (Tilt p A)) (n : ℕ) : unitBall A :=
  ⟨x.val.val n, (norm_val_le_one_iff _ _).mpr x.2⟩

@[simp] lemma coe_valInt (x : unitBall (Tilt p A)) (n : ℕ) :
    (valInt x n : A) = x.val.val n := rfl

lemma tendsto_valInt_of_approx (u : ℕ → unitBall A) (x : unitBall (Tilt p A))
    (hx : ∀ n, (p : unitBall A) ∣ valInt x n - u n) (n : ℕ) :
    Tendsto (fun k => u (n+k) ^ p ^ k) atTop (𝓝 (valInt x n)) := by
  refine tendsto_subtype_rng.mpr ?_
  exact tendsto_of_approx (x := x.val) (u := fun i => (u i).val) (r := fun _ => 1)
    (fun _ => one_pow p) (fun i => (u i).2)
    (fun i => by rw [mul_one]; exact (p_dvd _).mp (hx i)) n

omit [NormedAlgebra ℚ_[p] A] [NormPowClass A] [CompleteSpace A] in
private lemma unit_bound {x : A} {u : unitBall A} (hx : ‖x - u.val‖ ≤ (p : ℝ)⁻¹) :
    ‖x‖ ≤ 1 := by
  rw [← sub_add_cancel x u.val]
  exact (norm_add_le_max _ _).trans (max_le (hx.trans (pinv_lt_one p).le) u.2)

lemma existsUnique_approx (u : ℕ → unitBall A)
    (hu : ∀ n, (p : unitBall A) ∣ u (n+1) ^ p - u n) :
    ∃! x : unitBall (Tilt p A), ∀ n, (p : unitBall A) ∣ valInt x n - u n := by
  obtain ⟨z,hz⟩ := exists_approx (u := fun i => (u i).val) (r := fun _ => 1)
    (fun _ => one_pow p) (fun i => (u i).2)
    (fun i => by rw [mul_one]; exact (p_dvd _).mp (hu i))
  simp only [mul_one] at hz
  let x : unitBall (Tilt p A) :=
    ⟨z, (norm_val_le_one_iff z 0).mp (unit_bound (hz 0))⟩
  have hx (n : ℕ) : (p : unitBall A) ∣ valInt x n - u n :=
    (p_dvd _).mpr (hz n)
  refine ⟨x, hx, fun y hy => Subtype.ext (ext fun n => ?_)⟩
  exact congrArg Subtype.val (tendsto_nhds_unique (tendsto_valInt_of_approx u y hy n)
    (tendsto_valInt_of_approx u x hx n))

variable (p)

/-- Frobenius surjectivity for the ring of integers mod p. -/
lemma approx_integral [Perfectoid p A] (x : unitBall A) :
    ∃ y : unitBall A, (p : unitBall A) ∣ y^p - x := by
  obtain ⟨y, hy⟩ := Perfectoid.approx (p := p) x.val x.2
  have h := unit_bound hy
  rw [norm_pow_eq] at h
  have hy' : ‖y‖ ≤ 1 :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one (Fact.out : p.Prime).ne_zero).mp
      (by rwa [one_pow])
  exact ⟨⟨y, hy'⟩, (p_dvd _).mpr hy⟩

lemma exists_sharp_approx [Perfectoid p A] (x : unitBall A) :
    ∃ y : unitBall (Tilt p A), ‖y.val.sharp - x‖ ≤ (p : ℝ)⁻¹ := by
  choose f hf using (approx_integral (A := A) p)
  let u : ℕ → unitBall A := Nat.rec x (fun _ => f)
  obtain ⟨y, hy, _⟩ := existsUnique_approx u (fun n => hf (u n))
  exact ⟨y, (p_dvd _).mp (hy 0)⟩

end
end OAI.NumberTheory.Langlands.Tilt
