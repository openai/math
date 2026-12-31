module

public import OAI.NumberTheory.Langlands.LatticeModifications.BranchGeometry
public import OAI.NumberTheory.Langlands.Fpqc

/-!
# Local marking interface
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space _root_.OAI.NumberTheory.Langlands.Witt uBranch

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k}
variable {σ : Equiv.Perm E} {w : List (Step n E)}

/-- A choice of exact marker over the basic locus of an affine point. -/
structure Marker (x : uAtlas p k σ w ⊤ A) where
  pick {B : CommAlgCat.{0} k} [PerfectRing B p] (f : A ⟶ B)
    (h : ∀ q, point ((uAtlas ..).map f x) q ∈ uAtlas.basic p k σ w ⊤) : uBranch p k σ w ⊤ ⊤ B
  atlas_pick {B : CommAlgCat.{0} k} [PerfectRing B p] f h :
    (atlas ..).app (pick (B := B) f h) = (uAtlas ..).map f x
  map_pick {B C : CommAlgCat.{0} k} [PerfectRing B p] [PerfectRing C p]
    (f : A ⟶ B) (g : B ⟶ C) h h' :
    (uBranch ..).map g (pick f h) = pick (f ≫ g) h'

variable (p k n E) in
class LocalMarkerAPI : Prop where
  choose {A : CommAlgCat.{0} k} [PerfectRing A p] {σ : Equiv.Perm E}
      {w : List (Step n E)} (x : uAtlas p k σ w ⊤ A) :
    ∃ (B : CommAlgCat.{0} k) (f : A ⟶ B),
      PerfectRing B p ∧ f.hom.toRingHom.Flat ∧ Function.Surjective (primeMap f) ∧
        Nonempty (Marker ((uAtlas ..).map f x))
  lift_full {A : CommAlgCat.{0} k} [PerfectRing A p] {σ : Equiv.Perm E}
      {w : List (Step n E)} {a : ℕ} {t : ℕ∞}
      (r : MarkRange w a t ⊤) (d : uBranch p k σ w t ⊤ A)
      (hd : (marked.piece p k σ w a).mem ((result ..).app d)) :
    ∃ (B : CommAlgCat.{0} k) (f : A ⟶ B),
      PerfectRing B p ∧ f.hom.toRingHom.Flat ∧ Function.Surjective (primeMap f) ∧
        ∃ y, (lower p k σ w le_top le_top).app y = (uBranch ..).map f d

end OAI.NumberTheory.Langlands.LatticeModifications
