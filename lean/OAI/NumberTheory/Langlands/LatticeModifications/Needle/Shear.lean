module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Swap
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Pieces of a spectator comparison
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust


variable {K : Ac.{0}} [Tensor K]

namespace Shear

variable {m : Mill K Badge} {w : Swap m}
    {k : Key m} {k' : Key w.issue}
    {E : K} {H : Finset Badges}

/-- On this packet all new emissions are the old ones, padded by E. -/
def Tight (k : Key m) (k' : Key w.issue) (i : IsoA (m.car H ⊗ₒ E) (w.issue.car H)) : Prop :=
  ∀ j ∈ H, Pin.Moves ((k.pin H j).pad E) (k'.pin H j) i.hom

def term (i : IsoA (m.car H ⊗ₒ E) (w.issue.car H)) (A) :
    IsoA (m.term A H ⊗ₒ E) (w.issue.term A H) :=
  (tAssoc ..).trans ((IsoA.refl _).tensor i)

variable {i : IsoA (m.car H ⊗ₒ E) (w.issue.car H)} {j : Badges}

lemma Tight.select (h : Tight k k' i) (hj : j ∈ H) (A) :
    (term i A).hom ≫ₐ k'.select A H j = k.select A H j ▷ₐ E ≫ₐ (term i A).hom := by
  change ((tAssoc ..).hom ≫ₐ m.b.v A ◁ₐ i.hom) ≫ₐ m.b.v A ◁ₐ k'.e H j =
    (m.b.v A ◁ₐ k.e H j) ▷ₐ E ≫ₐ (tAssoc ..).hom ≫ₐ m.b.v A ◁ₐ i.hom
  have s : i.hom ≫ₐ k'.e H j = k.e H j ▷ₐ E ≫ₐ i.hom := (h j hj).e.symm
  rw [Mor.seq_assoc, ← wl_seq,s]
  strings

private theorem square {P R U B X X' : K}
    (a : Mor X (U ⊗ₒ X)) (a' : Mor X' (U ⊗ₒ X')) (f : Mor (X ⊗ₒ E) X')
    (s : RotorSet.Carries f (RotorSet.pad a E) a')
    (p : Mor U B) (g : Mor (P ⊗ₒ B) R) :
    ((tAssoc ..).hom ≫ₐ P ◁ₐ f) ≫ₐ P ◁ₐ (a' ≫ₐ p ▷ₐ _) ≫ₐ (tAssoc ..).inv ≫ₐ g ▷ₐ _ =
      (P ◁ₐ (a ≫ₐ p ▷ₐ _) ≫ₐ (tAssoc ..).inv ≫ₐ g ▷ₐ _) ▷ₐ E ≫ₐ
        (tAssoc ..).hom ≫ₐ R ◁ₐ f := by
  rw [Mor.seq_assoc,← Mor.seq_assoc (P ◁ₐ f),← wl_seq,← Mor.seq_assoc f,s]
  unfold RotorSet.pad
  strings

lemma Tight.emit (h : Tight k k' i) (hj : j ∈ H) (A B t) :
    (term i A).hom ≫ₐ w.issue.emit A B H j t =
      m.emit A B H j t ▷ₐ E ≫ₐ (term i B).hom :=
  square (m.r.turn H j) (w.issue.r.turn H j) _ (h j hj).emit
    (m.proj j t) (m.b.mul A j B)

end Shear

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
