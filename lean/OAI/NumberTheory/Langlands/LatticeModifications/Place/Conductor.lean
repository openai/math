module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Clef
public import OAI.NumberTheory.Langlands.TFun.TIso
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Horizontal tuner matching
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place

open CategoryTheory.Langlands
open Filter
open scoped Topology Ac

open Tone Mirror

section

variable {M N : Ac} [Tensor M] [Tensor N]

private lemma fuse {D E : TFun M N} (η : TI D E)
    {X Y Z : M} (f : Mor Z (X ⊗ₒ Y)) :
    D.map f ≫ₐ (D.mul X Y).inv =
      (η.app Z).hom ≫ₐ (E.map f ≫ₐ (E.mul X Y).inv) ≫ₐ
        (η.app X).inv ⊗ₐ (η.app Y).inv := by
  have m : (E.mul X Y).hom ≫ₐ (η.app _).inv =
      (η.app X).inv ⊗ₐ (η.app Y).inv ≫ₐ (D.mul X Y).hom := η.symm.mul _ _
  have k := congrArg
    (fun g => (E.mul X Y).inv ≫ₐ g ≫ₐ (D.mul X Y).inv) m
  simp at k
  rw [Mor.seq_assoc, ← k, ← raₐ% η.natural]
  simp

private lemma dance (E : TFun M N) {X Y Z A B C : M}
    (f : Mor Z (X ⊗ₒ Y)) (g : Mor C (A ⊗ₒ B)) :
    E.map (f ⊗ₐ g ≫ₐ (tInterchange X A Y B).inv) ≫ₐ (E.mul _ _).inv =
      (E.mul Z C).inv ≫ₐ

      (E.map f ≫ₐ (E.mul X Y).inv) ⊗ₐ (E.map g ≫ₐ (E.mul A B).inv) ≫ₐ
      (tInterchange ..).hom ≫ₐ (E.mul X A).hom ⊗ₐ (E.mul Y B).hom := by
  unfold tInterchange
  strings [E]

end

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]

variable {M : Ac.{0}} [Tensor M]

abbrev peer {g : Gear} (k : Clef g C) (w : TFun M.op g.N) : TFun M (FB C) :=
  (show TFun M g.N.op from w.op).seq k.J

variable {g : Gear} {k : Clef g C} {w : TFun M.op g.N}
    {F : TFun M (FB C)} (σ : TI (peer k w) F)

def tune (X A : M) (h : 0 < len C (win 1 (F A))) :
    Tone.Tuner k (w (X.op ⊗ₒ A.op)) (F X) where
  pad := F A
  pos := h
  e := (σ.app (X ⊗ₒ A)).trans (F.mul X A).symm

private lemma peer_dual {X Y Z : M} (j : Mor (X.op ⊗ₒ Y.op) Z.op) :
    k.J.map ((w.mul X.op Y.op).hom ≫ₐ w.map j).op ≫ₐ
      (k.J.mul (w X.op).op (w Y.op).op).inv =
      (peer k w).map j.unop ≫ₐ ((peer k w).mul X Y).inv := by
  change k.J.map ((w.map j).op ≫ₐ (w.mul ..).hom.op) ≫ₐ _ = _
  erw [k.J.map_seq, Mor.seq_assoc]
  rfl


lemma tune_pair {X Y Z A B D : M}
    {a : 0 < len C (win 1 (F A))} {b : 0 < len C (win 1 (F B))}
    {d : 0 < len C (win 1 (F D))}
    (f : Mor (X.op ⊗ₒ Y.op) Z.op) (j : Mor (A.op ⊗ₒ B.op) D.op)
    (φ : IsoA (F D) (F A ⊗ₒ F B))
    (h : F.map j.unop ≫ₐ (F.mul A B).inv = φ.hom) :
    (tune σ X A a).Matches (tune σ Y B b) (tune σ Z D d)
      ((w.mul _ _).hom ≫ₐ w.map ((tInterchange ..).hom ≫ₐ f ⊗ₐ j))
      (F.map f.unop ≫ₐ (F.mul X Y).inv) φ := by
  unfold Tuner.Matches
  apply (peer_dual (X := (X ⊗ₒ A)) (Y := (Y ⊗ₒ B)) _).trans
  let f' : Mor Z (X ⊗ₒ Y) := f.unop
  let j' : Mor D (A ⊗ₒ B) := j.unop
  change F.map j' ≫ₐ (F.mul A B).inv = φ.hom at h
  apply (fuse σ (f' ⊗ₐ j' ≫ₐ (tInterchange ..).inv)).trans
  rw [dance F, h]
  change _ = ((σ.app (Z ⊗ₒ D)).hom ≫ₐ (F.mul Z D).inv) ≫ₐ
    (F.map f' ≫ₐ (F.mul X Y).inv) ⊗ₐ φ.hom ≫ₐ (tInterchange ..).hom ≫ₐ
    ((F.mul X A).hom ≫ₐ (σ.app (X ⊗ₒ A)).inv) ⊗ₐ
    ((F.mul Y B).hom ≫ₐ (σ.app (Y ⊗ₒ B)).inv)
  simp only [tMap_seq,Mor.seq_assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Place
