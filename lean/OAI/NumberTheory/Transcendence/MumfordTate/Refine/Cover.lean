module

public import Mathlib.Data.Fintype.Sigma

public import Mathlib.CategoryTheory.FinCategory.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Cart

/-! # Compatible covers on finite diagrams

Given covers on vertices, construct a refinement that is compatible
with the entire diagram simultaneously. On vertex i we fiber-product
the covers of j, over all arrows i→j (pullbacks along composites are
identified). If on all targets of nonidentity outgoing arrows
the given covers were trivial, the refined cover here is exactly
the original one (up to iso).

Also, properties of the inner faces in Cartesian cubes.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence

namespace Cube

/-! ## Properties of inner faces of a Cartesian cube -/

variable {ι : Type} {C : Type*} [Category* C]
    {X : Cube ι ⥤ C}
variable (P : MorphismProperty C)
  [P.IsMultiplicative] [P.IsStableUnderBaseChange]

lemma IsCartesian.property (h : IsCartesian X)
    {a b : Cube ι} (f : a ⟶ b)
    (good : ∀ i ∈ a.unop, i ∉ b.unop → P (X.map (stop (one i)))) :
    P (X.map f) := by
  classical
  induction n : a.unop.card using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases k : a.unop ⊆ b.unop
    · obtain rfl := Opposite.unop_injective (Finset.Subset.antisymm k (subset f))
      rw [Subsingleton.elim f (𝟙 _), X.map_id]
      exact P.id_mem _
    obtain ⟨i,ha,hb⟩ := Finset.not_subset.mp k
    let c : Cube ι := Opposite.op (a.unop.erase i)
    let l : a ⟶ c := face (Finset.erase_subset ..)
    let r : c ⟶ b := face (Finset.subset_erase.mpr ⟨subset f, hb⟩)
    rw [Subsingleton.elim f (l ≫ r), X.map_comp]
    apply P.comp_mem
    · have pb := h l (tooth ha) (stop _) (stop _) (by simp [c]; grind) (by simp [c]; grind)
      exact P.of_isPullback pb.flip (good i ha hb)
    · have lt : c.unop.card < _ := Finset.card_erase_lt_of_mem ha
      rw [n] at lt
      exact ih _ lt r (fun j hj ↦ good j (subset l hj)) rfl

end Cube

namespace Refine

variable {C : Type*} [Category* C]
  {J : Type} [SmallCategory J] [FinCategory J]
  {X : J ⥤ C} {Y : J → C}
  (f : ∀ i, Y i ⟶ X.obj i)
variable [HasPullbacks C]

namespace Refined

def u (i : J) : AllPull
    (fun a : (j : J) × (i ⟶ j) ↦ X.map a.2)
    (fun a ↦ f a.1) :=
  Classical.ofNonempty

def q {i k : J} (g : i ⟶ k) : (u f i).W ⟶ Y k := (u f i).q ⟨k,g⟩

def map {i j : J} (g : i ⟶ j) : (u f i).W ⟶ (u f j).W :=
  (u f j).lift ((u f i).p ≫ X.map g)
    (fun a ↦ q f (g ≫ a.2)) (by
      intro a
      rw [Category.assoc, ← X.map_comp]
      apply (u f i).comm)

@[reassoc (attr := simp)]
lemma map_p {i j : J} (g : i ⟶ j) :
    map f g ≫ (u f j).p = (u f i).p ≫ X.map g :=
  AllPull.lift_p ..

@[reassoc (attr := simp)]
lemma map_q {i j k : J} (g : i ⟶ j) (h : j ⟶ k) :
    map f g ≫ q f h = q f (g ≫ h) :=
  AllPull.lift_q ..

end Refined
open Refined

def refined : J ⥤ C where
  obj i := (u f i).W
  map := map f
  map_id i := (u f i).hom_ext (by simp) (by
    rintro ⟨k,g⟩
    change _ ≫ q f g = _ ≫ q f g
    simp)
  map_comp g h := (u f _).hom_ext (by simp) (by
    rintro ⟨k,g⟩
    change _ ≫ q f g = _ ≫ q f g
    simp)

def refinedMap : refined f ⟶ X where
  app i := (u f i).p
  naturality _ _ g := map_p f g

def refinedLeg (i : J) : (refined f).obj i ⟶ Y i := q f (𝟙 i)

@[reassoc]
lemma refined_comm (i : J) :
    refinedLeg f i ≫ f i = (refinedMap f).app i :=
  ((u f i).comm ⟨i,𝟙 i⟩).trans (by dsimp [refinedMap]; simp)

variable (P : MorphismProperty C)
  [P.IsMultiplicative] [P.IsStableUnderBaseChange]

lemma refined_property (i : J) (h : ∀ j : J, (i ⟶ j) → P (f j)) :
    P ((refinedMap f).app i) :=
  (u f i).property_p P (fun a ↦ h a.1 a.2)

lemma refinedLeg_property (i : J) [Subsingleton (i ⟶ i)]
    (h : ∀ j : J, (i ⟶ j) → i ≠ j → P (f j)) :
    P (refinedLeg f i) := by
  refine (u f i).property_q P ⟨i,𝟙 i⟩ ?_ ?_
  · rintro ⟨j,g⟩ ne
    refine h j g ?_
    rintro rfl
    apply ne
    rw [Subsingleton.elim g (𝟙 _)]
  · simpa using P.id_mem (X.obj i)

end Refine
end OAI.NumberTheory.Transcendence
