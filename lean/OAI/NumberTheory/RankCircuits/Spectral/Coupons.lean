module

public import OAI.NumberTheory.RankCircuits.Spectral.Codes

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

variable {X Y : Type*}

/-- Read `u` as a ratio drawn from systems `U * G^d` (denominator)
and `U * G^n` (numerator). -/
def Draw (u : X → ℂ) (U G : Submodule ℂ (X → ℂ)) (d n : ℕ) : Prop :=
  ∃ b : X → ℂ, (∀ x, b x ≠ 0) ∧ b ∈ U * G^d ∧ b*u ∈ U * G^n

namespace Draw

variable {u v : X → ℂ} {U V G : Submodule ℂ (X → ℂ)} {d n d' n' : ℕ}

theorem zero_zero : Draw u U G 0 0 ↔ Below (cell u) U := by
  simp [Draw, below_cell]

theorem pullback (h : Draw u U G d n) (p : Y → X) :
    Draw (u ∘ p) (pull p U) (pull p G) d n := by
  obtain ⟨b,nz,den,num⟩ := h
  refine ⟨b ∘ p, fun _ => nz _, ?_, ?_⟩
  · rw [← map_pow, ← map_mul]
    exact pull_mem p den
  · rw [← map_pow, ← map_mul]
    exact pull_mem p num

theorem mono (h : Draw u U G d n) (le : Below U V) :
    Draw u V G d n := by
  obtain ⟨b,nz,den,num⟩ := h
  obtain ⟨k,knz,hk⟩ := le
  have step m t (ht : t ∈ U * G^m) : k*t ∈ V * G^m := by
    induction ht using Submodule.mul_induction_on' with
    | mem_mul_mem _ h₁ _ h₂ =>
      rw [← mul_assoc]
      exact Submodule.mul_mem_mul (hk _ h₁) h₂
    | add _ _ _ _ h₁ h₂ =>
      rw [mul_add]
      exact Submodule.add_mem _ h₁ h₂
  exact ⟨k*b, fun x => mul_ne_zero (knz x) (nz x),
    step _ _ den, by rw [mul_assoc]; exact step _ _ num⟩

theorem mul (h : Draw u U G d n) (h' : Draw v V G d' n') :
    Draw (u*v) (U*V) G (d+d') (n+n') := by
  obtain ⟨b,nz,den,num⟩ := h
  obtain ⟨b',nz',den',num'⟩ := h'
  refine ⟨b*b', fun x => mul_ne_zero (nz x) (nz' x), ?_, ?_⟩
  · rw [pow_add, mul_mul_mul_comm U]
    exact Submodule.mul_mem_mul den den'
  · rw [pow_add, mul_mul_mul_comm U, mul_mul_mul_comm b]
    exact Submodule.mul_mem_mul num num'

end Draw

end OAI.NumberTheory.RankCircuits.Spectral
