module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Rect
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Swap identity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac Classical
open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {P : Pool W.Live} {d : Model k P}

namespace Wires.Frame

/-- Two coherence hypotheses used in the swap identity. -/
structure Rotates (F : W.Frame d) : Prop where
  assoc (u v w : P.Word) (h₁ h₂ h₃ h₄)
    (f : Mor (u.obj ⊗ₒ v.obj ⊗ₒ w.obj) (u.obj ⊗ₒ v.obj ⊗ₒ w.obj)) :
    F.put ((u.pair v h₁).pair w h₂)
      ((tAssoc _ _ _).hom ≫ₐ f ≫ₐ (tAssoc _ _ _).inv) =
    F.put (u.pair (v.pair w h₃) h₄) f
  braid (u v w : P.Word) (h₁ h₂ h₃ h₄)
    (f : Mor ((v.obj ⊗ₒ u.obj) ⊗ₒ w.obj) ((v.obj ⊗ₒ u.obj) ⊗ₒ w.obj)) :
    F.put ((u.pair v h₁).pair w h₂)
      ((tBraid _ _).hom ▷ₐ _ ≫ₐ f ≫ₐ (tBraid _ _).inv ▷ₐ _) =
    F.put ((v.pair u h₃).pair w h₄) f

open Mor

private theorem inv_assoc_nat {X Y Z X' Y' Z' : W.C}
    (f : Mor X X') (g : Mor Y Y') (h : Mor Z Z') :
    (tAssoc _ _ _).inv ≫ₐ (f ⊗ₐ g) ⊗ₐ h =
      f ⊗ₐ g ⊗ₐ h ≫ₐ (tAssoc _ _ _).inv := by
  rw [← seq_aid ((f ⊗ₐ g) ⊗ₐ h), ← (tAssoc X' Y' Z').hom_inv, raₐ% tAssoc_nat,
    IsoA.inv_hom_seq]

private theorem swap {X Y T : W.C} (c : Corner X Y) (f : Mor (X ⊗ₒ T) (X ⊗ₒ T)) :
    let a := tAssoc X Y T
    let b := tAssoc Y X T
    let s := tBraid X Y
    a.hom ≫ₐ c.e ⊗ₐ (c.pad T).read f ≫ₐ a.inv =
      (c.p ⊗ₐ c.i ≫ₐ s.inv) ▷ₐ T ≫ₐ
      (s.hom ▷ₐ T ≫ₐ
        (b.hom ≫ₐ Y ◁ₐ f ≫ₐ b.inv) ≫ₐ
        s.inv ▷ₐ T) ≫ₐ
      (s.hom ≫ₐ c.i ⊗ₐ c.p) ▷ₐ T := by
  dsimp only
  simp only [wr_seq, seq_assoc]
  rw [← raₐ% wr_seq (tBraid X Y).inv (tBraid X Y).hom,
    ← raₐ% wr_seq (tBraid X Y).inv (tBraid X Y).hom,
    IsoA.inv_hom, tMap_aid, aid_seq, aid_seq,
    raₐ% tAssoc_nat, inv_assoc_nat,
    raₐ% tMap_seq_tMap, raₐ% tMap_seq_tMap]
  simp [Corner.read, Corner.e]

variable {F : W.Frame d}

theorem Rotates.swap_eq (h : F.Rotates) (hF : F.Sound)
    (u z t : P.Word) (hu : Disjoint u.rows t.rows) (hz : Disjoint z.rows t.rows)
    (huz : Disjoint u.rows z.rows)
    (c : Corner u.obj z.obj) (f : Mor (u.obj ⊗ₒ t.obj) (u.obj ⊗ₒ t.obj)) :
    F.put u c.e * F.put (z.pair t hz) ((c.pad t.obj).read f) =
      F.put (u.pair z huz) ((tBraid _ _).hom ≫ₐ c.i ⊗ₐ c.p) *
      F.put (u.pair t hu) f *
      F.put (u.pair z huz) (c.p ⊗ₐ c.i ≫ₐ (tBraid _ _).inv) := by
  have h₁ : Disjoint u.rows (z.pair t hz).rows := by
    rw [Pool.Word.rows_pair]; exact Finset.disjoint_union_right.mpr ⟨huz,hu⟩
  have h₂ : Disjoint z.rows (u.pair t hu).rows := by
    rw [Pool.Word.rows_pair]; exact Finset.disjoint_union_right.mpr ⟨huz.symm,hz⟩
  have h₃ : Disjoint (u.pair z huz).rows t.rows := by
    rw [Pool.Word.rows_pair]; exact Finset.disjoint_union_left.mpr ⟨hu,hz⟩
  have h₄ : Disjoint (z.pair u huz.symm).rows t.rows := by
    rw [Pool.Word.rows_pair]; exact Finset.disjoint_union_left.mpr ⟨hz,hu⟩
  rw [← hF.pair u _ h₁, ← h.assoc u z t huz h₃, swap,
    hF.seq, hF.seq, h.braid u z t huz h₃ huz.symm h₄, h.assoc z u t _ _ hu h₂,
    hF.put_pad_left, hF.put_pad, hF.put_pad]
