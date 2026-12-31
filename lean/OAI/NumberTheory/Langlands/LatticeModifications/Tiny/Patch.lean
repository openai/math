module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Positive
public import OAI.NumberTheory.Langlands.ShapeBatch
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# A patching diagram

Tensor identity relating a packet-level and a term-level plug.
Laying out the spectator wires too so the term-wise comparison
will just be whiskering.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Patch
open Supply
open scoped Ac
set_option autoImplicit false
variable {N : Ac.{0}} [Tensor N]

/-- Reformat a term input. -/
def front (X D A B Z : N) :
    IsoA ((X ⊗ₒ D) ⊗ₒ ((A ⊗ₒ B) ⊗ₒ Z))
      ((X ⊗ₒ A) ⊗ₒ (D ⊗ₒ (B ⊗ₒ Z))) :=
  ((IsoA.refl _).tensor (tAssoc ..)).trans (tInterchange ..)

variable {X D A B P Q R Y E W : N}

/-- Reformat the raw multiplier, carrying battery and spectator. -/
def pin (Z : N) (y : Mor (Y ⊗ₒ B) Q) (f : Mor D (Y ⊗ₒ E)) :
    Mor (D ⊗ₒ (B ⊗ₒ Z)) (Q ⊗ₒ (E ⊗ₒ Z)) :=
  f ▷ₐ _ ≫ₐ (tInterchange ..).hom ≫ₐ y ▷ₐ _

/-- Before injecting a term, path into the meeting of wires. -/
def stage (X A B Z : N) (f : Mor D (Y ⊗ₒ E)) :
    Mor ((X ⊗ₒ D) ⊗ₒ ((A ⊗ₒ B) ⊗ₒ Z))
      (((X ⊗ₒ A) ⊗ₒ (Y ⊗ₒ B)) ⊗ₒ (E ⊗ₒ Z)) :=
  (front ..).hom ≫ₐ
    _ ◁ₐ (f ▷ₐ _ ≫ₐ (tInterchange ..).hom) ≫ₐ
      (tAssoc ..).inv

lemma patch (Z : N) (x : Mor (X ⊗ₒ A) P) (y : Mor (Y ⊗ₒ B) Q)
    (w : Mor (R ⊗ₒ (A ⊗ₒ B)) W)
    (m : Mor (X ⊗ₒ Y) R) (n : Mor (P ⊗ₒ Q) W)
    (h : x ⊗ₐ y ≫ₐ n = (tInterchange ..).hom ≫ₐ m ▷ₐ _ ≫ₐ w)
    (f : Mor D (Y ⊗ₒ E)) :
    ((front ..).hom ≫ₐ x ▷ₐ _) ≫ₐ Insert.one n (pin Z y f) =
      Insert.one m f ▷ₐ _ ≫ₐ (tInterchange ..).hom ≫ₐ w ▷ₐ _ := by
  refine Eq.trans (b := stage X A B Z f ≫ₐ (x ⊗ₐ y ≫ₐ n) ▷ₐ _) ?_ ?_
  · unfold stage front pin Insert.one tInterchange
    strings
  · rw [h]
    unfold stage front Insert.one tInterchange
    strings

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Patch
