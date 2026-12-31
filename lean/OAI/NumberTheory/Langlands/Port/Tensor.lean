module

public import OAI.NumberTheory.Langlands.TensorPortBasic
public import OAI.NumberTheory.Langlands.ShapeBatch
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcBasic

/-! # Tensor product of ports -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Port

open scoped Ac

variable {C : Ac} [Tensor C] {X Y X' Y' : C}

private theorem middle {Z Z' W W' : C}
    (a : Mor W W') (b : Mor X X') (c : Mor Y Y') (d : Mor Z Z') :
    ((a ⊗ₐ b) ⊗ₐ (c ⊗ₐ d)) ≫ₐ (tInterchange ..).hom =
    (tInterchange ..).hom ≫ₐ ((a ⊗ₐ c) ⊗ₐ (b ⊗ₐ d)) := by
  let m (X Y Z : C) := (tAssoc X Y Z).inv ≫ₐ
    ((tBraid X Y).hom ▷ₐ Z) ≫ₐ (tAssoc Y X Z).hom
  have h : (b ⊗ₐ (c ⊗ₐ d)) ≫ₐ m X' Y' Z' = m X Y Z ≫ₐ (c ⊗ₐ (b ⊗ₐ d)) := by
    unfold m
    rw [← Mor.seq_assoc, tAssoc_inv_nat]
    simp only [Mor.seq_assoc]
    rw [← Mor.seq_assoc ((b ⊗ₐ c) ⊗ₐ d), tMap_seq_tMap, tBraid_nat, Mor.seq_aid,
      ← tAssoc_nat, ← Mor.seq_assoc (_ ▷ₐ _), tMap_seq_tMap, Mor.aid_seq]
  change _ ≫ₐ (tAssoc ..).hom ≫ₐ (W' ◁ₐ m X' Y' Z') ≫ₐ (tAssoc ..).inv =
    ((tAssoc ..).hom ≫ₐ (W ◁ₐ m X Y Z) ≫ₐ (tAssoc ..).inv) ≫ₐ _
  rw [← Mor.seq_assoc, tAssoc_nat]
  simp only [Mor.seq_assoc]
  rw [← Mor.seq_assoc (a ⊗ₐ _), tMap_seq_tMap, Mor.seq_aid, h, ← tAssoc_inv_nat,
    ← Mor.seq_assoc (_ ◁ₐ _), tMap_seq_tMap, Mor.aid_seq]

def tensor (p : Port X X') (q : Port Y Y') : Port (X ⊗ₒ Y) (X' ⊗ₒ Y') :=
  Quotient.liftOn₂ p q
    (fun a b => mk (a.passive ⊗ₒ b.passive)
      ((tInterchange ..).trans (a.iso.tensor b.iso)))
    (by
      rintro a b a' b' ⟨e,he⟩ ⟨d,hd⟩
      refine mk_eq_mk.mpr ⟨e.tensor d,?_⟩
      have h := middle (aid X) (aid Y) e.hom d.hom
      rw [tMap_aid] at h
      rw [IsoA.tensor_hom, IsoA.trans_hom, IsoA.tensor_hom, ← Mor.seq_assoc, h,
        Mor.seq_assoc, tMap_seq_tMap, he, hd]; rfl)

theorem tensor_mk (P Q : C) (e : IsoA (X ⊗ₒ P) X') (d : IsoA (Y ⊗ₒ Q) Y') :
    (mk P e).tensor (mk Q d) =
      mk (P ⊗ₒ Q) ((tInterchange ..).trans (e.tensor d)) :=
  rfl

end OAI.NumberTheory.Langlands.Port

