module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Fibers
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Henselization
public import Mathlib.RingTheory.Henselian
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Properties of affine henselization

We assemble the henselian property, pointwise universal property, and
compatibility with integral base change as a node. We also give convenience
definitions: applying regions to towers, lifting from characteristic p.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes
open CategoryTheory Limits AlgebraicGeometry Spread

/-- Affine henselization properties and extension of neighborhoods. -/
class HenFacts : Prop where
  henselian (p : ℕ) (X : Scheme.{0}) [IsAffine X] :
    HenselianRing Γ(Hen p X, ⊤) (Ideal.span {(p : Γ(Hen p X, ⊤))})
  pt (p : ℕ) (X : Scheme.{0}) [IsAffine X] (A : Type) [CommRing A]
      [HenselianRing A (Ideal.span {(p : A)})] :
    Function.Bijective ((Hen.π p X).pt : (Hen p X).pt A → _)
  integral (p : ℕ) {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y]
      (f : Y ⟶ X) [IsIntegralHom f] :
    IsPullback (Hen.map p f) (Hen.π p Y) (Hen.π p X) f
  extend {p : ℕ} {X Y Z : Scheme.{0}} [IsAffine X] [IsAffine Z]
      (f : Y ⟶ X) [IsIntegralHom f]
      {g : Z ⟶ Y} (hg : IsNeighborhood p g) :
    ∃ (W : Scheme.{0}) (j : W ⟶ X), IsAffine W ∧ IsNeighborhood p j ∧
      ∃ s, s ≫ g = pullback.fst f j

namespace Zone
variable (z : Zone) {I : Type} [Preorder I] (T : Tower I)

/-- Restrict a tower to any absolute region. -/
abbrev tower : Tower I where
  obj i := z.on (T.obj i)
  map h := z.map (T.map h)
  map_refl i := by simp
  map_comp _ _ := by rw [← z.map_comp, T.map_comp]

instance [OrderTop I] [Stages I] [T.Good] : (z.tower T).Good :=
  Tower.Cartesian.good_of_qcqs (Y := T) (f := fun _ => z.incl _)
    (fun _ _ h => z.sq (T.map h)) (fun _ => inferInstance) (fun _ => inferInstance)
end Zone

namespace Hen
variable (p : ℕ) {X Y Z : Scheme.{0}} [IsAffine X]

instance low_iso : IsIso ((low p).map (π p X)) :=
  Zone.iso_of_pt _ (fun {A} _ h => pt _ _ (by
    change (p : A) = 0 at h
    rw [h]
    exact IsNilpotent.zero))

/-- Lift from a characteristic-p scheme through henselization. -/
def liftLow (f : Y ⟶ X) (h : InRegion (Low p) Y) : Y ⟶ Hen p X :=
  (low p).lift f h ≫ inv ((low p).map (π p X)) ≫ (low p).incl _

@[reassoc (attr := simp)]
lemma liftLow_π (f : Y ⟶ X) (h : InRegion (Low p) Y) :
    liftLow p f h ≫ π p X = f := by
  rw [liftLow, Category.assoc, Category.assoc, ← (low p).map_incl, IsIso.inv_hom_id_assoc]
  exact (low p).lift_incl f h

lemma ext_low (h : InRegion (Low p) Y) {a b : Y ⟶ Hen p X}
    (e : a ≫ π p X = b ≫ π p X) : a = b := by
  apply Scheme.Hom.ext_pt
  intro A _ y
  have : (p : A) = 0 := h y
  apply (pt p X (A := A) (by rw [this]; exact IsNilpotent.zero)).injective
  rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, e]

lemma liftLow_naturality {X' : Scheme.{0}} [IsAffine X']
    {f : Y ⟶ X} (h : InRegion (Low p) Y)
    {f' : Z ⟶ X'} (h' : InRegion (Low p) Z)
    (a : Y ⟶ Z) (b : X ⟶ X') (w : a ≫ f' = f ≫ b) :
    a ≫ liftLow p f' h' = liftLow p f h ≫ map p b := by
  apply ext_low _ h
  rw [Category.assoc, Category.assoc, naturality, liftLow_π_assoc, liftLow_π, w]

end Hen
end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes
