module

public import OAI.NumberTheory.Langlands.LatticeModifications.Furnace
import OAI.NumberTheory.Langlands.Spigot.Coal
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Lighting a furnace
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust

open scoped Ac

variable {K : Ac.{0}} [Tensor K]

theorem zoomTakes (B : Badges) (z : Zoom) :
    Book.Takes B (B.withZoom z) (fun A => Badges.withZoom A z) :=
  Book.takes_image (fun _ _ _ _ h => (Prod.mk.inj h).1) (Finset.Subset.refl _)

private lemma rank_tensorBook {α : Type} [DecidableEq α] {r : K → ℝ}
    (rank : Spigot.IsRank r) (one : r (tUnit K) = 1)
    (X : α → K) (x : ∀ i, r (X i) = 1) (A : Finset α) :
    r ((tensorBook X).v A) = 1 := by
  induction A using Finset.induction_on with
  | empty => exact (rank.iso (tensorBook.strong X ∅).unit_iso.iso.symm).trans one
  | @insert i A hi ih =>
    have cat : CatWords {i} A (insert i A) := ⟨by simpa, by simp⟩
    rw [← rank.iso ((tensorBook.strong X _).mul_iso cat (Finset.Subset.refl _)).iso,
      rank.tensor, ih, ← rank.iso (tensorBook.one X i), x, one_mul]

namespace Furnace
variable {L : Furnace K} {r : K → ℝ}

private lemma heated_single (l : L.Lit r) (z : Zoom) (j : Badges) :
    Spigot.Hot ⟨_,(L.mill z).r.turn {j} j⟩ :=
  (l.source _).hot.send (tensorBook.one (fun i => (L.torch z i).carrier) j).hom_isIso
    (RotorSet.make_single (fun i => (L.torch z i).val) j)

theorem Lit.light (l : L.Lit r) (B : Badges) (z : Zoom)
    (v : L.b.Valid (B.withZoom z)) : (L.mill z).Lit B r := by
  have m : (L.mill z).r.Valid B.powerset := RotorSet.make_valid ..
  refine ⟨⟨v.pull (zoomTakes B z), m⟩, ?_, ?_⟩
  · intro H h j hj
    have c := cat_sdiff (Finset.singleton_subset_iff.mpr hj)
    exact ((heated_single l z j).blanket_pad _).send (m.strong.mul_iso c h)
      (m.carries c h (Finset.mem_singleton_self _))
  · exact fun H _ => rank_tensorBook l.rank l.one (fun i => (L.torch z i).carrier)
      (fun _ => (l.source _).rank) H

end Furnace

namespace Mill
variable {α : Type} [DecidableEq α] {m : Mill K α} {B : Finset α}

private lemma pad_valid (v : m.Valid B) (p : Book K (Finset α))
    (s : (m.r.book.tensor p).Strong B.powerset) : (m.pad p).Valid B := by
  refine ⟨v.book,s,?_⟩
  intro A D C j ad sub hj
  change ((tInterchange ..).hom ≫ₐ m.r.book.mul .. ⊗ₐ p.mul ..) ≫ₐ
    (m.r.turn C j ▷ₐ _ ≫ₐ (tAssoc ..).hom) =
    (m.r.turn A j ▷ₐ _ ≫ₐ (tAssoc ..).hom) ▷ₐ _ ≫ₐ (tAssoc ..).hom ≫ₐ
    _ ◁ₐ ((tInterchange ..).hom ≫ₐ m.r.book.mul .. ⊗ₐ p.mul ..)
  calc
    _ = (tInterchange ..).hom ≫ₐ
        (m.r.book.mul A D C ≫ₐ m.r.turn C j) ⊗ₐ p.mul A D C ≫ₐ
        (tAssoc ..).hom := by strings
    _ = _ := by
      rw [v.rotor.link ad sub hj]
      unfold tInterchange
      strings

private lemma pad_lit {r : K → ℝ} (l : m.Lit B r) (rank : Spigot.IsRank r)
    (p : Book K (Finset α)) (light : ∀ H, r (p.v H) = 1)
    (s : (m.r.book.tensor p).Strong B.powerset) : (m.pad p).Lit B r := by
  refine ⟨pad_valid l.valid p s, ?_, ?_⟩
  · exact fun H h j hj => (l.heated H h j hj).blanket_pad _
  · intro H h
    change r (m.car H ⊗ₒ p.v H) = 1
    rw [rank.tensor, light, l.light H h, mul_one]

end Mill

namespace Furnace

theorem Lit.light_padded {L : Furnace K} {r : K → ℝ} (l : L.Lit r)
    (tensor : ∀ (a b : Book K Badges) B,
      a.Strong B → b.Strong B → (a.tensor b).Strong B)
    (B : Badges) (z : Zoom) (v : L.b.Valid (B.withZoom z))
    (X : K) (x : r X = 1) : (L.padded z X).Lit B r := by
  have h := l.light B z v
  exact Mill.pad_lit h l.rank (pads X)
    (rank_tensorBook l.rank l.one (fun _ => X) (fun _ => x))
    (tensor _ _ _ h.valid.rotor.strong (tensorBook.strong ..))

end Furnace

end OAI.NumberTheory.Langlands.LatticeModifications.Dust
