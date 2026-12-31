module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Conjugacy classes of cyclic subgroups
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open Subgroup (zpowers mem_zpowers)
variable {Γ : Type} [Group Γ]

/-- Relation on elements: generating conjugate cyclic subgroups. -/
def cycSetoid (Γ : Type) [Group Γ] : Setoid Γ where
  r x y := ∃ a, (zpowers x).map (MulAut.conj a).toMonoidHom = zpowers y
  iseqv := by
    refine ⟨?_,?_,?_⟩
    · exact fun x => ⟨1,by simp⟩
    · rintro x y ⟨a,h⟩
      refine ⟨a⁻¹, ?_⟩
      rw [← h, Subgroup.map_map]
      simp [MonoidHom.map_zpowers, MulAut.conj_apply, mul_assoc]
    · rintro x y z ⟨a,h⟩ ⟨b,k⟩
      refine ⟨b*a, ?_⟩
      rw [← k, ← h, Subgroup.map_map]
      simp [MonoidHom.map_zpowers, MulAut.conj_apply, mul_assoc]

abbrev Classes (Γ : Type) [Group Γ] := Quotient (cycSetoid Γ)

def cOne (Γ : Type) [Group Γ] : Classes Γ := Quotient.mk _ 1

def delta (i : Classes Γ) := i.out

theorem cover (x : Γ) :
    ∃ (i : Classes Γ) (a : Γ), zpowers (a*x*a⁻¹) = zpowers (delta i) := by
  let i : Classes Γ := Quotient.mk _ x
  obtain ⟨a,h⟩ := Quotient.exact i.out_eq.symm
  refine ⟨i,a, ?_⟩
  rw [MonoidHom.map_zpowers] at h
  exact h

theorem delta_one : delta (cOne Γ) = 1 := by
  obtain ⟨a,h⟩ := Quotient.exact (cOne Γ).out_eq.symm
  simp at h
  change (cOne Γ).out ∈ (⊥ : Subgroup Γ)
  rw [h]
  exact mem_zpowers _
