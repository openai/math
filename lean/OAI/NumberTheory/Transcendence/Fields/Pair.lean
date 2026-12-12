module

public import OAI.NumberTheory.Transcendence.Fields.Option

/-! Algebraic independence of pairs. -/

@[expose] public section

namespace IntermediateField

universe u

variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E] {x y : E}

theorem ai_pair_iff :
    AlgebraicIndependent F ![x, y] ↔
      Transcendental F y ∧ Transcendental F⟮y⟯ x := by
  rw [← algebraicIndependent_equiv (finSuccEquiv 1).symm, ai_option]
  rw [algebraicIndependent_singleton_iff 0, Set.range_unique]
  rfl

theorem ai_pair_comm :
    AlgebraicIndependent F ![x, y] ↔ AlgebraicIndependent F ![y, x] :=
  algebraicIndependent_equiv' (Equiv.swap 0 1) (by ext i; fin_cases i <;> rfl)

theorem ai_pair_iff' :
    AlgebraicIndependent F ![x, y] ↔
      Transcendental F x ∧ Transcendental F⟮x⟯ y := by
  rw [ai_pair_comm, ai_pair_iff]

open Polynomial in
theorem isAlgebraic_of_add_mul {K : IntermediateField F E}
    (ha : x + y ∈ K) (hm : x * y ∈ K) :
    IsAlgebraic K x := by
  refine ⟨X^2 + (C ⟨_, hm⟩ - C ⟨_, ha⟩ * X), ?_, ?_⟩
  · intro hz
    have := congrArg (fun p : Polynomial K => p.coeff 2) hz
    simp at this
  · simp
    ring


/-- Universe-flexible variant of `replace_finite`. -/
theorem _root_.AlgebraicIndependent.replace_of_finite {I : Type*} [Finite I] {a b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ i, IsAlgebraic ↥(adjoin F (Set.range b)) (a i)) :
    AlgebraicIndependent F b := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin I
  let g : ULift.{u} (Fin n) ≃ I := Equiv.ulift.trans e.symm
  rw [← algebraicIndependent_equiv g] at ha ⊢
  apply ha.replace_finite
  rw [g.surjective.range_comp]
  exact fun _ => h _

theorem _root_.AlgebraicIndependent.pair_add_mul (h : AlgebraicIndependent F ![x, y]) :
    AlgebraicIndependent F ![x+y, x*y] := by
  apply h.replace_of_finite
  let K := adjoin F (Set.range ![x+y, x*y])
  have ha : x + y ∈ K := subset_adjoin F _ ⟨0, rfl⟩
  have hm : x * y ∈ K := subset_adjoin F _ ⟨1, rfl⟩
  intro i
  fin_cases i
  · exact isAlgebraic_of_add_mul ha hm
  · exact isAlgebraic_of_add_mul ((add_comm x y) ▸ ha : y + x ∈ K) ((mul_comm x y) ▸ hm)

end IntermediateField
