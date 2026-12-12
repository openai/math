module

import OAI.NumberTheory.Transcendence.Eff.Finite
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellAPI

/-!
# Quantifying over finite categories

As with `SIndex`, semidecision of existence has no invariance
requirement beyond uniformity of semidecision in displayed data.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Effective

namespace SemiCat

variable (J : SIndex) (H : J → J → SIndex)
    (one : (i : J) → H i i)
    (mul : (i j k : J) → H i j → H j k → H i k)

def Laws : Prop :=
  (∀ i j f, mul i i j (one i) f = f) ∧
  (∀ i j f, mul i j j f (one j) = f) ∧
  ∀ i j k l f g h, mul i k l (mul i j k f g) h = mul i j l f (mul j k l g h)

abbrev cat (e : Laws J H one mul) : SmallCategory J where
  Hom i j := H i j
  id := one
  comp := mul _ _ _
  id_comp _ := e.1 ..
  comp_id _ := e.2.1 ..
  assoc _ _ _ := e.2.2 ..

abbrev fin (e : Laws J H one mul) : @FinCategory J (cat J H one mul e) :=
  @FinCategory.mk _ (cat J H one mul e) J.fintype (fun i j => (H i j).fintype)

abbrev index (α : Type) [Fintype α] : SIndex :=
  @SIndex.mk α inferInstance
    (SimpleIndex.exists_rep α).choose (SimpleIndex.exists_rep α).choose_spec

lemma test (p : (J : Type) → [SmallCategory J] → [FinCategory J] → Prop) :
    (∃ (J : Type) (_ : SmallCategory J) (_ : FinCategory J), p J) ↔
    (∃ J H one mul, ∃ e : Laws J H one mul,
      @p J (cat J H one mul e) (fin J H one mul e)) := by
  constructor
  · rintro ⟨K,c,f,h⟩
    exact ⟨index K, fun i j => index (i ⟶ j), _, _,
      ⟨@Category.id_comp K c, @Category.comp_id K c, @Category.assoc K c⟩, h⟩
  · exact fun ⟨_,_,_,_,_,h⟩ => ⟨_,_,_,h⟩

lemma semi_exists [CellEnum] :
    Can (ALL p : (J : Type) → [SmallCategory J] → [FinCategory J] → Prop,
      (ECAT J, ALL [FinCategory J], semi (p J)) ⟶ₑ
      semi (∃ (J : Type) (_ : SmallCategory J) (_ : FinCategory J), p J)) := by
  eff_intro p h
  rw [test]
  eff_apply can_semi_exists
  · eff
  eff_intro K
  eff_apply can_semi_exists
  · eff
  eff_intro G
  eff_apply can_semi_exists
  · eff
  eff_intro (o, ho)
  eff_apply can_semi_exists
  · eff
  eff_intro (m, hm)
  eff_apply can_semi_exists_proof
  · unfold Laws
    eff
  eff_intro e
  let := cat K G o m e
  let : ∀ (i j : K), ERep (i ⟶ j) := fun _ _ => (G ..).rep
  eff_apply h
  eff_split
  · eff
  eff_split
  · eff_intro i j
    eff_change finData (G i j)
    eff
  eff_split
  · eff_apply ho
  · eff_apply hm

open AlgebraicGeometry

lemma exists_diagram [AGBasic] :
    Can (ERING R, ECAT I,
      ALL p : (I ⥤ SchFT R) → Prop,
      (EDIAG I R F, semi (p F)) ⟶ₑ
      semi (∃ F, p F)) := by
  eff_intro R _ _ _ _ I _ _ _ _ p
  eff_intro h
  rw [(show Function.Surjective (DDiagram.obj (J := I) (R := R)) from DDiagram.surj).exists]
  eff_apply can_semi_exists
  · eff
  eff_intro F
  eff_apply h
  eff

lemma exists_cell [CellAPI] :
    Can (ECAT I, ALL p : Cell I → Prop,
      (EIDXCELL I A, semi (p A)) ⟶ₑ
      semi (∃ A, p A)) := by
  eff_intro I _ _ _ _ p
  eff_intro h
  rw [(show Function.Surjective (fun A : SIdxCell I => A.obj) from SIdxCell.surj).exists]
  eff_apply can_semi_exists
  · eff
  eff_intro A
  eff_apply h
  eff

end SemiCat
end OAI.NumberTheory.Transcendence.Effective
