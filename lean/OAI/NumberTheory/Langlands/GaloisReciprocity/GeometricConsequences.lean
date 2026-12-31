module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Consequences
public import OAI.NumberTheory.Langlands.FamilyStatement
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective
import OAI.NumberTheory.Langlands.GaloisReciprocity.Reciprocity
import OAI.NumberTheory.Langlands.GaloisReciprocity.ExtraClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.ExactLocalCompatibility
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.SpineClosure

/-!
# Exact family compatibility and companions
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticGeometry.Langlands FundamentalCurve
open scoped Period.Canonical LocalWD.Canonical

attribute [local instance]
  _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.spine _root_.OAI.NumberTheory.Langlands.WeightMonodromy.spine backbone reciprocitySpine
  _root_.OAI.NumberTheory.Langlands.WeightMonodromy.exactLocalCompatibility

theorem consequences : Consequences := by
  have := coreAll.1
  have := coreAll.2.1
  obtain ⟨B,_⟩ := HaveBase.valid
  obtain ⟨T,_⟩ := HaveTower.valid B
  apply consequencesFinal T
  intro F _ _ p _ ι n hn
  have : NeZero n := ⟨hn.ne'⟩
  exact (coreResult.field F ι).reciprocity n

open FRep _root_.Filter

theorem familyComparison {F : Type} [Field F] [NumberField F]
    {I : Type*} [Nonempty I] (A : I → TraceMember F) (z : FinPlace F → AlgClosure ℚ)
    (first : ∀ i, ∀ᶠ v in degreeOne F, (A i).X.aFrobTrace v = (A i).ι (z v)) :
    ((∃ i, (A i).X.Geometric) ↔ FamilySize z) ∧
    (FamilySize z → ∃ E : IntermediateField ℚ (AlgClosure ℚ),
      FiniteDimensional ℚ E ∧ Family.Compatible E A) := by
  have := consequences.compatibility
  exact Family.comparison A consequences.family z first

/-- Dictionary: generic fibre assertions in the models theorem. -/
theorem modelGeneric {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {j : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} [NumberField E]
    (v : FinPlace E) (M : X.MatrixModel j E (algebraMap E v.Comp)) :
    (X.Simple → (M.generic.map (algebraMap _ (AlgebraicClosure v.Comp))).Simple) ∧
    ∀ {q : ℕ} [Fact q.Prime] (j' : AlgClosure ℚ →+* QpBar q),
      (∀ x : E, ‖j' x‖ = v.toPlace.abv x) →
      ∃ τ : v.Comp →+* QpBar q, Continuous τ ∧
        (∀ x : E, τ (algebraMap E _ x) = j' x) ∧
        ∀ Y, X.Companions j Y j' → (M.generic.map τ).Iso Y := by
  let := consequences.companions
  refine ⟨M.generic_absolute v, ?_⟩
  intro q _ j' h
  obtain ⟨⟨w,τ⟩,e⟩ := pEmbeddingRes_surjective (j'.comp E.val.toRingHom)
  have eq : w = v := by
    ext x
    rw [← FinPlace.abv_int_lt_one_iff, ← FinPlace.abv_int_lt_one_iff,
      ← norm_pEmbeddingRes w τ, e, ← h]
    rfl
  subst w
  exact ⟨τ.1, τ.2.continuous, DFunLike.congr_fun e, fun _ hY =>
    M.generic_iso _ τ.2.continuous j' (DFunLike.congr_fun e) hY⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
