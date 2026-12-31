module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.FareChit

import OAI.NumberTheory.Langlands.StringDiagramTactic

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.EqualShift
import OAI.NumberTheory.Langlands.DustStack

/-!
# Identifying plain words
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


open scoped Ac

namespace Stock

variable {N : Ac.{0}} [Tensor N] {F : Badges} {w : Weave N Badge} {c : Cost N}
  {a b d : Cell Badge} (h : Stock F c w)
include h

lemma compat (j : Join a b d) (m : d.Fits F) :
    w.mult a b d ≫ₐ w.retain d = w.retain a ⊗ₐ w.retain b ≫ₐ w.mul a b d := by
  rw [Weave.retain,h.valid.compat j m,Bits.top_res j.2.left,Bits.top_res j.2.right]
  rfl

lemma retain_iso (m : a.Fits F) (e : a.G = ∅) : (w.retain a).IsIso := by
  cases a; cases e
  have : Subsingleton (Bits (∅ : Finset Badges)) :=
    ⟨fun x y => Subtype.ext ((subset_empty.mp x.sub).trans (subset_empty.mp y.sub).symm)⟩
  apply Mor.IsIso.seq
  · exact ⟨w.retract _, h.valid.split m, h.valid.plain m.sub⟩
  · exact (bipro.singleton _ (Bits.top ∅)).hom_isIso

def unplug {D : Finset Badges} (e : D = ∅) : IsoA (w.car D) (tUnit N) :=
  e.symm ▸ h.valid.rotor.strong.unit_iso.iso.symm

def plainIso (m : a.Fits F) (e : a.G = ∅) : IsoA (w.v a) (w.b.v a.A) :=
  (h.retain_iso m e).iso.trans (((IsoA.refl _).tensor (h.unplug e)).trans (tRUnit _))

lemma unplug_mul {A B D : Finset Badges} (x : A = ∅) (y : B = ∅) (z : D = ∅) :
    w.r.book.mul A B D ≫ₐ (h.unplug z).hom =
    (h.unplug x).hom ▷ₐ _ ≫ₐ (tLUnit ..).hom ≫ₐ (h.unplug y).hom := by
  subst A B D
  let p := h.unplug rfl
  apply ((tRight (w.car ∅)).map_isIso p.inv_isIso).cancel_left.mp
  change w.r.book.unit ▷ₐ _ ≫ₐ _ = p.inv ▷ₐ _ ≫ₐ p.hom ▷ₐ _ ≫ₐ _
  rw [←Mor.seq_assoc,h.valid.rotor.strong.lunit (empty_subset _),←Mor.seq_assoc (p.inv ▷ₐ _),
    ←wr_seq,IsoA.inv_hom,tMap_aid,Mor.aid_seq]

lemma cell_wrap (j : Join a b d) (m : d.Fits F) (ma : a.Fits F) (mb : b.Fits F)
    (x : a.G = ∅) (y : b.G = ∅) (z : d.G = ∅) :
    Wrap (w.b.mul a.A b.A d.A) (w.mult a b d)
      (h.plainIso ma x) (h.plainIso mb y) (h.plainIso m z) := by
  change w.mult a b d ≫ₐ w.retain d ≫ₐ _ ◁ₐ (h.unplug z).hom ≫ₐ (tRUnit ..).hom =
    (w.retain a ≫ₐ _ ◁ₐ (h.unplug x).hom ≫ₐ (tRUnit ..).hom) ⊗ₐ
    (w.retain b ≫ₐ _ ◁ₐ (h.unplug y).hom ≫ₐ (tRUnit ..).hom) ≫ₐ _

  rw [←Mor.seq_assoc,h.compat j m,Mill.mul,Mor.seq_assoc,Mor.seq_assoc,
      ←Mor.seq_assoc _ (_ ◁ₐ (h.unplug z).hom),←tMap_seq,Mor.seq_aid,h.unplug_mul x y]
  dsimp only [tInterchange,IsoA.trans,IsoA.tensor,IsoA.refl,IsoA.symm]
  strings

end Stock

namespace Stock

variable {N : Ac.{0}} [Tensor N] {T : Tray} {w : Weave N Badge} {c : Cost N}
    (h : Stock T.badges c w) (n : T.Names) {A B C : Tokens}
include h n

def bareIso (s : A ⊆ T.kit.tokens) (p : A.Plain) :
    IsoA ((T.weaveBook w).v A) (w.b.v (T.base A)) :=
  h.plainIso (n.fits s) (p.dust _)

lemma wrap (j : CatWords A B C) (s : C ⊆ T.kit.tokens) (p : C.Plain) :
    Wrap (w.b.mul (T.base A) (T.base B) (T.base C)) ((T.weaveBook w).mul A B C)
      (h.bareIso n (j.left.trans s) (p.mono j.left))
      (h.bareIso n (j.right.trans s) (p.mono j.right))
      (h.bareIso n s p) :=
  h.cell_wrap (n.join j s) _ _ _ _ _ _

end Stock


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
