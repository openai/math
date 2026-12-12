module

public import OAI.NumberTheory.Vojta.Unbounded.Truncated.HeightInequality
public import OAI.NumberTheory.Vojta.Comparison.Counting

public section
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison

namespace OAI.NumberTheory.Vojta.Unbounded

variable {X : Scheme.{0}} {E : Type} [Field E] (F : Type) [Field F] [Algebra F E]

lemma pointField_eq (x : X.pt E) :
    pointField F x.hom = IntermediateField.adjoin F (Set.range x.evalRes) := by
  rfl

/-- FK(P) is the least intermediate field of F → E over which P is defined. -/
lemma pointField_le_iff (x : X.pt E) (L : IntermediateField F E) :
    pointField F x.hom ≤ L ↔ ∃ y : X.pt L, y.map (algebraMap L E) = x := by
  rw [pointField_eq, IntermediateField.adjoin_le_iff,
    Scheme.pt.exists_map_field_iff, Scheme.pt.range_eval,
    show Set.range (algebraMap L E) = L from Subtype.range_coe]

variable {K : Type} [Field K] {π : X ⟶ sp K} [Algebra K E]

/-- FK(P) is F adjoined the field of the point over K,
as in Vojta.AlgPoint. -/
lemma pointField_adjoin (P : Pt π E) :
    pointField F P.val = IntermediateField.adjoin F ((points P).field : Set E) := by
  rfl

lemma exists_lift_of_embedding (P : Pt π E) (σ : E →ₐ[K] AlgebraicClosure K) :
    ∃ x : AlgPt π, x.val = spMap σ.toRingHom ≫ P.val := by
  refine ⟨⟨_, ?_⟩, rfl⟩
  rw [Category.assoc, P.property]
  exact (Sp.map_comp σ.toRingHom _).symm.trans (congrArg Sp.map σ.comp_algebraMap)

/-- Every point over E in Theorem A has both the embedding and the lift. -/
lemma exists_embedding_lift [NumberField E] [NumberField K] (P : Pt π E) :
    ∃ (σ : E →ₐ[K] AlgebraicClosure K) (x : AlgPt π), x.val = spMap σ.toRingHom ≫ P.val :=
  ⟨IsAlgClosed.lift, exists_lift_of_embedding P _⟩

lemma support_lift {P : Pt π E} {σ : E →ₐ[K] AlgebraicClosure K} {x : AlgPt π}
    (hx : x.val = spMap σ.toRingHom ≫ P.val) :
    supp x.val = supp P.val := by
  rw [hx]
  exact (schemePoint P).support_map σ.toRingHom

end OAI.NumberTheory.Vojta.Unbounded
