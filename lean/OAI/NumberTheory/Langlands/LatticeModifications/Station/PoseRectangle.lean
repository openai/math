module

public import OAI.NumberTheory.Langlands.LatticeModifications.CatWords.SlotProduct
public import OAI.NumberTheory.Langlands.LatticeModifications.PoseMerge
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Rectangle

/-!
# Instantiating the palette at pose rectangles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Station

open CategoryTheory.Langlands


set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  (r : Station I l y) (q : ∀ i, Vocalist R p (C i)) (g : Gears) (P : Reserve)
  {A B D : Badges} (h : CatWords A B D)

local notation "cart" => r.capsule (fun i => Vocalist.vox (q i)) g P

omit [VelocityKit.{0}] in
include h in
lemma capsuleMass {C : I → Ac.{0}}
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    (d : ∀ i, Vox R p (C i)) (i) :
    (r.capsule d g P D).mass i =
      (r.capsule d g P A).mass i * (r.capsule d g P B).mass i := by
  simp only [capsule]
  rw [h.reserve_mass, h.weight_mul, mul_mul_mul_comm]

variable (dis : Disjoint A.slots B.slots)
include h dis

def capsulePair : Aerial.Pairing (cart A).aerial (cart B).aerial (cart D).aerial where
  iso i := r.bundleMerge (q i) P h i
  unit _ := h.reserve_unit _ _ _ _ _ dis

lemma capsuleRectangle (U : UFrame I)
    (X : Set (Σ i, r.poses A i)) (Y : Set (Σ i, r.poses B i)) (Z : Set (Σ i, r.poses D i))
    (hh : ∀ᶠ i in U.f, ∀ x y z, (z : r.poses D i).Projects x → z.Projects y →
      (⟨i, z⟩ ∈ Z ↔ ⟨i, x⟩ ∈ X ∧ ⟨i, y⟩ ∈ Y)) :
    Capsule.Rectangle (cart A) (cart B) (cart D) U (r.capsulePair q g P h dis) X Y Z where
  mass := .of_forall (r.capsuleMass g P h _)
  split := by
    filter_upwards [hh] with i hi z hz
    have hx := z.projects_restrict (A := A) (Finset.image_subset_image h.left)
    have hy := z.projects_restrict (A := B) (Finset.image_subset_image h.right)
    obtain ⟨xa, yb⟩ := (hi _ _ _ hx hy).mp hz
    exact ⟨_, _, xa, yb, r.cut_merge _ _ h hx hy⟩
  pair := by
    filter_upwards [hh] with i hi x y hx hy
    have xa := Venue.Pose.zip_left h x y
    have yb := Venue.Pose.zip_right h x y dis
    exact ⟨_, (hi _ _ _ xa yb).mpr ⟨hx, hy⟩, r.cut_merge _ _ h xa yb⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Station
