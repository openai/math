module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Dust
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Emissions on products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust

open scoped Ac

namespace Mill

variable {α : Type} {N : Ac.{0}} [Tensor N]
variable {m : Mill N α}
variable {F A B C D i j : Finset α} {G H J : Finset (Finset α)}

/-- The multiplication with word arguments rather than cells. -/
abbrev prod (m : Mill N α) (A B C : Finset α) (G H J : Finset (Finset α)) :
    Mor (m.term A G ⊗ₒ m.term B H) (m.term C J) :=
  m.mul ⟨A,G⟩ ⟨B,H⟩ ⟨C,J⟩

variable [DecidableEq α]
namespace Valid
variable (v : m.Valid F)
include v

lemma prod_braid (ab : CatWords A B C) (hc : C ⊆ F)
    (gh : CatWords G H J) (hj : J ⊆ F.powerset) :
    m.prod A B C G H J = (tBraid ..).hom ≫ₐ m.prod B A C H G J := by
  change (tInterchange ..).hom ≫ₐ m.b.mul A B C ⊗ₐ m.r.book.mul G H J =
    _ ≫ₐ (tInterchange ..).hom ≫ₐ m.b.mul B A C ⊗ₐ m.r.book.mul H G J
  rw [v.book.braid ab hc, v.rotor.strong.braid gh hj]
  unfold tInterchange
  strings

lemma prod_iso (h : (m.b.mul A B C).IsIso)
    (gh : CatWords G H J) (hj : J ⊆ F.powerset) :
    (m.prod A B C G H J).IsIso :=
  (tInterchange ..).hom_isIso.seq
    (h.iso.tensor (v.rotor.strong.mul_iso gh hj).iso).hom_isIso

omit v [DecidableEq α] in
lemma prod_eq : m.prod A B C G H J =
    (tInterchange ..).hom ≫ₐ m.b.mul A B C ⊗ₐ m.r.book.mul G H J := rfl

lemma turn_left (gh : CatWords G H J) (hj : J ⊆ F.powerset) (hi : i ∈ G) (k) :
    m.r.book.mul G H J ≫ₐ m.turn J i k =
      m.turn G i k ▷ₐ _ ≫ₐ (tAssoc ..).hom ≫ₐ _ ◁ₐ m.r.book.mul G H J := by
  unfold turn
  rw [← Mor.seq_assoc, v.rotor.link gh hj hi]
  strings

lemma emit_left {A' : Finset α} (ab : CatWords A B C)
    (ci : CatWords C i D) (ai : CatWords A i A') (hd : D ⊆ F)
    (gh : CatWords G H J) (hj : J ⊆ F.powerset) (hi : i ∈ G) (k) :
    m.prod A B C G H J ≫ₐ m.emit C D J i k =
      m.emit A A' G i k ▷ₐ _ ≫ₐ m.prod A' B D G H J := by
  have ba : CatWords B A' D :=
    deg_cat (by rw [← ai.add, ← add_assoc, ab.symm.add, ci.add])
  rw [prod_eq, prod_eq, v.book.braid ab (ci.left.trans hd), v.book.braid ba.symm hd]
  unfold tInterchange emit
  calc
    _ = (tInterchange ..).hom ≫ₐ (tBraid ..).hom ▷ₐ _ ≫ₐ
        _ ◁ₐ (m.r.book.mul G H J ≫ₐ m.turn J i k) ≫ₐ (tAssoc ..).inv ≫ₐ
        (m.b.mul B A C ▷ₐ _ ≫ₐ m.b.mul C i D) ▷ₐ m.r.book.v J := by
      unfold tInterchange; strings
    _ = _ := by
      rw [v.turn_left gh hj hi, v.book.assoc ab.symm ci ai ba hd]
      unfold tInterchange; strings

lemma emit_right {B' : Finset α} (ab : CatWords A B C)
    (ci : CatWords C i D) (bi : CatWords B i B') (hd : D ⊆ F)
    (gh : CatWords G H J) (hj : J ⊆ F.powerset) (hi : i ∈ H) (k) :
    m.prod A B C G H J ≫ₐ m.emit C D J i k =
      _ ◁ₐ m.emit B B' H i k ≫ₐ m.prod A B' D G H J := by
  have ab' : CatWords A B' D :=
    deg_cat (by rw [← bi.add, ← add_assoc, ab.add, ci.add])
  rw [v.prod_braid ab (ci.left.trans hd) gh hj, Mor.seq_assoc,
    v.emit_left ab.symm ci bi hd gh.symm hj hi, v.prod_braid ab' hd gh hj]
  strings

lemma prod_right_iso (ha : A ⊆ F)
    (gh : CatWords G H J) (hj : J ⊆ F.powerset) :
    (m.prod A ∅ A G H J).IsIso := by
  apply v.prod_iso _ gh hj
  have hu : (m.b.v A ◁ₐ m.b.unit).IsIso := (tLeft _).map_isIso v.book.unit_iso
  apply Mor.IsIso.of_seq_right _ hu
  rw [v.book.runit ha]
  exact IsoA.hom_isIso _

private lemma commute_of_pair
    (ai : CatWords A i B) (aj : CatWords A j C)
    (bj : CatWords B j D) (ci : CatWords C i D) (hd : D ⊆ F)
    (gh : CatWords G H J) (hJ : J ⊆ F.powerset) (hi : i ∈ G) (hj : j ∈ H) (k l) :
    m.emit A B J i k ≫ₐ m.emit B D J j l =
      m.emit A C J j l ≫ₐ m.emit C D J i k := by
  have hb := bj.left.trans hd
  have hc := ci.left.trans hd
  have ha := ai.left.trans hb
  have e (X : Finset α) : CatWords X ∅ X := deg_cat (by simp)
  apply (v.prod_right_iso ha gh hJ).cancel_left.mp
  conv =>
    lhs
    rw [← Mor.seq_assoc, v.emit_left (e A) ai ai hb gh hJ hi, Mor.seq_assoc,
      v.emit_right (e B) bj (e j).symm hd gh hJ hj]
  conv =>
    rhs
    rw [← Mor.seq_assoc, v.emit_right (e A) aj (e j).symm hc gh hJ hj, Mor.seq_assoc,
      v.emit_left aj ci ai hd gh hJ hi]
  strings

/-- Emits of distinct grains commute (when all indicated concatenations are admitted). -/
lemma emit_comm
    (ai : CatWords A i B) (aj : CatWords A j C)
    (bj : CatWords B j D) (ci : CatWords C i D) (hd : D ⊆ F)
    (hJ : J ⊆ F.powerset) (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j) (k l) :
    m.emit A B J i k ≫ₐ m.emit B D J j l =
      m.emit A C J j l ≫ₐ m.emit C D J i k :=
  v.commute_of_pair ai aj bj ci hd (cat_sdiff (Finset.singleton_subset_iff.mpr hi)) hJ
    (Finset.mem_singleton_self _) (Finset.mem_sdiff.mpr ⟨hj,by simpa using ne.symm⟩) k l

end Valid


/-- Pad the carrier inventory G by H, landing in J. -/
def enlarge (m : Mill N α) (A : Finset α) (G H J : Finset (Finset α)) :
    Mor (m.term A G ⊗ₒ m.car H) (m.term A J) :=
  (tAssoc ..).hom ≫ₐ m.b.v A ◁ₐ m.r.book.mul G H J

lemma Valid.enlarge_iso (v : m.Valid F) (A)
    (gh : CatWords G H J) (hJ : J ⊆ F.powerset) :
    (m.enlarge A G H J).IsIso :=
  (tAssoc ..).hom_isIso.seq ((tLeft _).map_isIso (v.rotor.strong.mul_iso gh hJ))

lemma Valid.emit_enlarge (v : m.Valid F) (A B)
    (gh : CatWords G H J) (hJ : J ⊆ F.powerset) (hi : i ∈ G) (k) :
    m.enlarge A G H J ≫ₐ m.emit A B J i k =
      m.emit A B G i k ▷ₐ _ ≫ₐ m.enlarge B G H J := by
  unfold enlarge emit
  calc
    _ = (tAssoc ..).hom ≫ₐ _ ◁ₐ (m.r.book.mul G H J ≫ₐ m.turn J i k) ≫ₐ
        (tAssoc ..).inv ≫ₐ m.b.mul A i B ▷ₐ _ := by strings
    _ = _ := by rw [v.turn_left gh hJ hi]; strings

end Mill

end OAI.NumberTheory.Langlands.LatticeModifications.Dust
