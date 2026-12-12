module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.Pair

/-!
# Paired expressions and the transport property

For EP thm:transport. Arbitrary base predicate here. The intended predicate is
"paired letter (peak or loop)" at fixed embeddings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport

open Drive Matrix

variable {K : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime]

/-- Paired expressions: binary sums, tensors (including empty) such as a
sum of tensor products of letters. -/
inductive IsExpression
    (letter : ∀ {ι : Type} [DecidableEq ι] [Fintype ι], Pair K p ι → Prop) :
    ∀ {ι : Type} [DecidableEq ι] [Fintype ι], Pair K p ι → Prop
  | of_letter {ι : Type} [DecidableEq ι] [Fintype ι] {X : Pair K p ι} :
      letter X → IsExpression letter X
  | trivial (ι : Type) [DecidableEq ι] [Fintype ι] :
      IsExpression letter (Pair.trivial K p ι)
  | sum {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
      {X : Pair K p ι} {Y : Pair K p κ} :
      IsExpression letter X → IsExpression letter Y → IsExpression letter (X.sum Y)
  | tens {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
      {X : Pair K p ι} {Y : Pair K p κ} :
      IsExpression letter X → IsExpression letter Y → IsExpression letter (X.tens Y)

namespace Pair

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Common rational kernel for a family of right rows. -/
def rightKernel (X : Pair K p ι) (α : ι → qbar)
    {A : Type} [CommRing A] [Algebra qbar A] (τ : GL ι A) :
    Submodule ℚ (ι → ℚ) :=
  ⨅ w : A →ₐ[qbar] ℂ, LinearMap.ker
    (row X.right ((qbar.val ∘ α) ᵥ* ((GeneralLinearGroup.map w.toRingHom τ)⁻¹).val))

/-- Conclusion of EP thm:transport for the fixed paired expression `X`. We always
give passages to the original right complex embedding. We do not need the quantitative
hypotheses and we relax the family requirements: any finite type affine parameter scheme
over qbar, with family of comparison transports correctly specializing at a p-adic point.
The field to be fixed in making passages is arbitrary. -/
def Transports (X : Pair K p ι) (ρ : qbar →+* ℂ_[p]) : Prop :=
  ∀ (α : ι → qbar)
    (A : Type) [CommRing A] [Algebra qbar A] [Algebra.FiniteType qbar A]
    (z : A →+* ℂ_[p]) (_ : z.comp (algebraMap qbar A) = ρ)
    (τ : GL ι A) (_ : GeneralLinearGroup.map z τ = X.tr)
    (C : Submodule ℚ (ι → ℚ)),
    Set.InjOn (row X.left (qbar.val ∘ α)) C →
      X.CanMove C (X.rightKernel α τ)

/-- There are always admissible families, with generic parameter, even requiring
arbitrary finitely many extra functions with specified values. -/
theorem family_exists (X : Pair K p ι) (ρ : qbar →+* ℂ_[p]) {s : Set ℂ_[p]} (hs : s.Finite) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra qbar A) (_ : Algebra.FiniteType qbar A)
      (z : A →+* ℂ_[p]) (_ : z.comp (algebraMap qbar A) = ρ)
      (τ : GL ι A) (_ : GeneralLinearGroup.map z τ = X.tr),
      Function.Injective z ∧ s ⊆ Set.range z := by
  let t := (Set.range (Function.uncurry X.tr.val) ∪ Set.range (Function.uncurry X.tr.inv)) ∪ s
  let := ρ.toAlgebra
  let A := Algebra.adjoin qbar t
  have ht : t.Finite := ((Set.finite_range _).union (Set.finite_range _)).union hs
  let m : Matrix ι ι A := of fun i j =>
    ⟨X.tr.val i j, Algebra.subset_adjoin (.inl (.inl ⟨(i,j), rfl⟩))⟩
  let n : Matrix ι ι A := of fun i j =>
    ⟨X.tr.inv i j, Algebra.subset_adjoin (.inl (.inr ⟨(i,j), rfl⟩))⟩
  have hi : Function.Injective A.val.toRingHom.mapMatrix (α := Matrix ι ι A) :=
    Matrix.map_injective Subtype.val_injective
  refine ⟨A, _, _, ?_, A.val.toRingHom, rfl, ⟨m, n, ?_, ?_⟩, Units.ext rfl,
    Subtype.val_injective, fun x hx => ⟨⟨x, Algebra.subset_adjoin (.inr hx)⟩, rfl⟩⟩
  · exact A.fg_iff_finiteType.mp ⟨ht.toFinset, by rw [Set.Finite.coe_toFinset]⟩
  · apply hi
    rw [map_mul, map_one]
    exact X.tr.mul_inv
  · apply hi
    rw [map_mul, map_one]
    exact X.tr.inv_mul

end Pair
end OAI.NumberTheory.Transcendence.Exponential.Transport
