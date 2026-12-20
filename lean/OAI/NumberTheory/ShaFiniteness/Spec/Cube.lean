module

public import OAI.NumberTheory.ShaFiniteness.Base
import Mathlib.Algebra.BigOperators.Fin

/-!
# Edges and periods
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec


/-- One switch request. -/
structure Job (u : Param) where
  edge : Fin u.d → ℤ
  valid : IsEdge edge
  τ : u.Γ

variable {u : Param}

instance : Finite (Job u) := by
  let f (j : Job u) : {e // IsEdge (u:=u) e} × u.Γ := (⟨_,j.valid⟩, j.τ)
  have : {e | IsEdge (u:=u) e}.Finite :=
    (Set.Finite.pi' (fun _ => Set.finite_Icc (-1:ℤ) 1)).subset fun _ h i => abs_le.mp (h.1 i)
  have : Finite {e // IsEdge (u:=u) e} := this.to_subtype
  exact Finite.of_injective f (by rintro ⟨⟩ ⟨⟩; simp [f])

def bitWeight (i : Fin u.d) : ℤ := 2 ^ (i : ℕ)

def Job.weight (j : Job u) : ℤ := ∑ i, j.edge i * Spec.bitWeight i

/-- All requests made up front. -/
abbrev Requests (u : Param) := Fin u.d ⊕ Job u

def scale : Requests u → ℤ := Sum.elim bitWeight Job.weight

private lemma edge_scale (e) (he : IsEdge (u:=u) e) :
    (∑ i, e i * bitWeight i) ≠ 0 ∧ |∑ i, e i * bitWeight i| < 2 ^ u.d := by
  have digits (i) : ∃ a b : Fin 2, e i = (a:ℤ) - b := by
    have := abs_le.mp (he.1 i)
    exact ⟨⟨(e i).toNat, by omega⟩, ⟨(-e i).toNat, by omega⟩, by simp⟩
  choose a b hab using digits

  have ne : a ≠ b := fun h => he.2 (funext fun i => by rw [hab,h,sub_self]; rfl)
  rw [show (∑ i, e i * bitWeight i) =
      (finFunctionFinEquiv a : ℤ) - (finFunctionFinEquiv b : ℤ) by
    rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
    simp [hab,bitWeight, sub_mul, Finset.sum_sub_distrib]]
  have : (↑(2 ^ u.d : ℕ) : ℤ) = 2 ^ u.d := by push_cast; rfl
  have := finFunctionFinEquiv.injective.ne ne
  rw [abs_lt]
  omega

lemma scale_bounds (i : Requests u) : scale i ≠ 0 ∧ |scale i| < 2 ^ u.d := by
  cases i with
  | inl i =>
    unfold scale
    rw [Sum.elim_inl, bitWeight, abs_of_pos (by positivity)]
    exact ⟨by positivity, pow_lt_pow_right₀ (by decide) i.isLt⟩
  | inr j => exact edge_scale j.edge j.valid

end OAI.NumberTheory.ShaFiniteness.Spec
