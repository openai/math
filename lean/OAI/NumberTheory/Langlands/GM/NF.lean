module

public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Number subfields
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM


variable {k l : Type} [Field k] [Field l] [CharZero k] [CharZero l]

def NF (B : Subfield k) : Prop := FiniteDimensional ℚ B

variable (k) in
def alg : Subfield k := (algebraicClosure ℚ k).toSubfield

theorem mem_alg {x : k} : x ∈ alg k ↔ IsAlgebraic ℚ x :=
  mem_algebraicClosure_iff

def number : Subfield k ≃o IntermediateField ℚ k where
  toFun B := B.toIntermediateField fun q => by
    have h := (algebraMap ℚ B q).property
    rwa [← B.subtype.toRatAlgHom.commutes]
  invFun := IntermediateField.toSubfield
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

namespace NF

variable {B E : Subfield k}

private theorem iff : NF B ↔ FiniteDimensional ℚ (number B) := Iff.rfl

theorem bot : NF (⊥ : Subfield k) := by
  rw [iff, map_bot]
  infer_instance

theorem sup (h : NF B) (h' : NF E) : NF (B ⊔ E) := by
  rw [iff] at *
  rw [map_sup]
  exact IntermediateField.finiteDimensional_sup ..

theorem down (h : NF B) (le : E ≤ B) : NF E := by
  unfold NF at *
  let f := (Subfield.inclusion le).toRatAlgHom
  exact .of_injective f.toLinearMap f.injective

theorem algebraic (h : NF B) {x : k} (hx : x ∈ B) : IsAlgebraic ℚ x := by
  unfold NF at h
  exact ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨x,hx⟩ : B)).isIntegral.map B.subtype.toRatAlgHom).isAlgebraic

theorem le_alg (h : NF B) : B ≤ alg k :=
  fun _ hx => mem_alg.mpr (h.algebraic hx)

theorem exists_field (h : NF B) {ι : Type*} [Finite ι] (x : ι → k)
    (hx : ∀ i, IsAlgebraic ℚ (x i)) :
    ∃ E, NF E ∧ B ≤ E ∧ ∀ i, x i ∈ E := by
  let F := IntermediateField.adjoin ℚ (Set.range x)
  have hF : NF F.toSubfield := iff.mpr (show FiniteDimensional ℚ F from
    IntermediateField.finiteDimensional_adjoin
      (Set.forall_mem_range.mpr fun i => (hx i).isIntegral))
  exact ⟨_, h.sup hF, le_sup_left, fun i =>
    (le_sup_right (a := B) (b := F.toSubfield))
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i))⟩

theorem collect {ι : Type*} [Finite ι] (P : ι → Subfield k → Prop)
    (h : ∀ i, ∃ E, NF E ∧ P i E) :
    ∃ E, NF E ∧ ∀ i, ∃ D ≤ E, NF D ∧ P i D := by
  choose F hF hp using h
  unfold NF at hF
  have : NF (⨆ i, F i) := by
    have g : ∀ s : Finset ι, NF (s.sup F) :=
      fun s => Finset.sup_induction bot (fun _ h _ => sup h) (fun i _ => hF i)
    let := Fintype.ofFinite ι
    simpa [Finset.sup_eq_iSup] using g Finset.univ
  exact ⟨_,this,fun i => ⟨_,le_iSup F i,hF i,hp i⟩⟩

theorem map (h : NF B) (f : k →+* l) : NF (B.map f) := by
  unfold NF at *
  let g := ((f.comp B.subtype).codRestrict (B.map f)
    (fun x => show f x ∈ B.map f from ⟨x,x.property,rfl⟩)).toRatAlgHom
  apply FiniteDimensional.of_surjective g.toLinearMap
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

theorem comap (h : NF B) (f : l →+* k) : NF (B.comap f) := by
  unfold NF at *
  let g := ((f.comp (B.comap f).subtype).codRestrict B
    (fun x => x.property)).toRatAlgHom
  exact .of_injective g.toLinearMap g.injective

end NF

instance [IsAlgClosed k] : IsAlgClosed (alg k) :=
  @IsAlgClosure.isAlgClosed _ _ _ _ _ _ (algebraicClosure.isAlgClosure ℚ k)

theorem map_mem_alg (f : k →+* l) {x : k} (hx : x ∈ alg k) : f x ∈ alg l :=
  mem_alg.mpr ((mem_alg.mp hx).isIntegral.map f.toRatAlgHom).isAlgebraic

end OAI.NumberTheory.Langlands.GM
