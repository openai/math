module

public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
import OAI.NumberTheory.Langlands.Tensor.Diag

/-! # Tensor inequalities for the width argument -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor.Price

open Classical

variable {X K : Type} [Field K] {p : Price X K} {τ : Tariff K}

section Triangle

variable (x y z : X) (n : ℕ)

private def pair (α : Type) (x y : X) : Format X α :=
  Format.diag {x, y} (Finset.insert_nonempty ..)

private abbrev Idx (n : ℕ) := (Fin n × Fin n) × Fin (2 * n)

private def triangle : Format X (Idx n) :=
  ((pair _ x y).prod (pair _ y z)).prod (pair _ z x)

private def energy (i : Idx n) : ℝ := ((i.1.1 : ℝ) + i.1.2 - i.2)^2

private lemma valid : (triangle x y z n).LocalSum (energy n) := by
  let X' (i : Idx n) := (i.1.1 : ℝ)^2 - 2 * (i.1.1 : ℝ) * i.2
  let Y' (i : Idx n) := (i.1.2 : ℝ)^2 + 2 * (i.1.1 : ℝ) * i.1.2
  let Z' (i : Idx n) := (i.2 : ℝ)^2 - 2 * (i.1.2 : ℝ) * i.2
  rw [show energy n = fun i => X' i + Y' i + Z' i by funext; unfold energy X' Y' Z'; ring]
  refine .add (.add (.site x ?_) (.site y ?_)) (.site z ?_)
  · intro _ _ h
    unfold X'
    rw [h.1.1 (by simp), h.2 (by simp)]
  · intro _ _ h
    unfold Y'
    rw [h.1.1 (by simp), h.1.2 (by simp)]
  · intro _ _ h
    unfold Z'
    rw [h.1.2 (by simp), h.2 (by simp)]

private lemma triangle_face :
    p.eval (triangle x y z n) ({i | energy n i = 0}.indicator fun _ => 1) =
      p.eval (.diag {x,y,z} (Finset.insert_nonempty ..)) (fun _ : Fin n × Fin n => 1) := by
  let f (j : Fin n × Fin n) : Idx n := (j, ⟨j.1.val + j.2.val, by omega⟩)
  have test (i : Idx n) : energy n i = 0 ↔ f i.1 = i := by
    simp only [energy, sq_eq_zero_iff, sub_eq_zero]
    norm_cast
    exact ⟨fun h => Prod.ext rfl (Fin.ext h), fun h => congrArg (fun a => a.2.val) h⟩
  symm
  apply p.eval_pad f
  · intro u a b
    constructor
    · intro h hu
      simp at hu
      rcases hu with rfl|rfl|rfl
      · have h₁ : a.1 = b.1 := h.1.1 (by simp)
        have h₂ : a.1.val + a.2.val = b.1.val + b.2.val := congrArg Fin.val (h.2 (by simp))
        exact Prod.ext h₁ (Fin.ext (by omega))
      · exact Prod.ext (h.1.1 (by simp)) (h.1.2 (by simp))
      · have h₁ : a.2 = b.2 := h.1.2 (by simp)
        have h₂ : a.1.val + a.2.val = b.1.val + b.2.val := congrArg Fin.val (h.2 (by simp))
        exact Prod.ext (Fin.ext (by omega)) h₁
    · intro h
      by_cases hu : u ∈ ({x,y,z} : Finset X)
      · rw [h hu]
      · simp at hu
        simp [triangle, pair, hu]
  · intro a
    apply Set.indicator_of_mem
    exact (test _).mpr rfl
  · intro i hi
    apply Set.indicator_of_notMem
    exact fun h => hi ⟨_, (test _).mp h⟩

variable [ScoreAPI] (hp : p.Law τ)
include hp

private lemma triangle_aux (hn : 0 < n) :
    (p.width τ {x,y,z} + τ.side) * (Real.log n + Real.log n) ≤
      (p.gap τ x y + τ.side) * Real.log n +
      (p.gap τ y z + τ.side) * Real.log n +
      (p.gap τ z x + τ.side) * (Real.log 2 + Real.log n) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : Nonempty (Fin (2*n)) := Fin.pos_iff_nonempty.mp (by positivity)
  have h := hp.score.face_le (fun _ => 1) (.const 0) (valid x y z n) 0
    (fun _ _ => sq_nonneg _)
  rw [hp.score.const, hp.score.const, WithBot.coe_zero, add_zero, add_zero, triangle_face] at h
  have e {α β} [Finite α] [Finite β] (A : Format X α) (B : Format X β) :
      p.eval (A.prod B) (fun _ => 1) =
        p.eval A (fun _ => 1) + p.eval B (fun _ => 1) := by rw [← hp.prod]; simp
  rw [triangle, e, e] at h
  unfold pair at h
  rw [hp.diag_one, hp.diag_one, hp.diag_one, hp.diag_one,
    ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at h
  simpa [gap, Real.log_mul, hn.ne'] using h

end Triangle

/-- Half-perimeter bound from local-face degeneration of three wires. -/
public lemma Law.width_triangle_le [ScoreAPI] (hp : p.Law τ) (x y z : X) :
    2 * p.width τ {x,y,z} ≤ p.gap τ x y + p.gap τ y z + p.gap τ z x + τ.side := by
  by_contra! h
  let c := (p.gap τ z x + τ.side) * Real.log 2
  let d := 2 * p.width τ {x,y,z} - (p.gap τ x y + p.gap τ y z + p.gap τ z x + τ.side)
  have hd : 0 < d := sub_pos.mpr h
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (c / d))
  have npos := (Real.exp_pos _).trans hn
  have h₁ := (Real.lt_log_iff_exp_lt npos).mpr hn
  have h₂ := triangle_aux x y z n hp (by exact_mod_cast npos)
  rw [div_lt_iff₀ hd] at h₁
  dsimp [c, d] at h₁
  linarith only [h₁, h₂]

end OAI.NumberTheory.Langlands.Tensor.Price
