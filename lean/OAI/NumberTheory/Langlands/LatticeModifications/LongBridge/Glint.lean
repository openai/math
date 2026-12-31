module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Diamond
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Bounce calculus. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open Rees
variable {V : Type} {E : V → V → Type} {C D : Ac.{0}}

variable {X Y Z : Track E C}

def identity (X : Track E C) : Track.Hom X X :=
  ⟨fun _ => aid _,fun _ => by rw [Mor.seq_aid,Mor.aid_seq]⟩

def chain (a : X.Hom Y) (b : Y.Hom Z) : X.Hom Z :=
  ⟨fun _ => a.app _ ≫ₐ b.app _, fun _ => by
    rw [← Mor.seq_assoc, a.natural, Mor.seq_assoc, b.natural, Mor.seq_assoc]⟩

def ident (X : Track E C) : X.Iso X :=
  ⟨fun _ => IsoA.refl _,(identity X).natural⟩

def joinIso (a : X.Iso Y) (b : Y.Iso Z) : X.Iso Z :=
  ⟨fun _ => IsoA.trans (a.app _) (b.app _), (chain a.hom b.hom).natural⟩

def backIso (a : X.Iso Y) : Y.Iso X :=
  ⟨fun _ => (a.app _).symm, fun e => by
    rw [IsoA.symm_hom, IsoA.symm_hom]
    rw [← IsoA.hom_seq_eq_iff, ← Mor.seq_assoc, ← a.natural, Mor.seq_assoc, IsoA.hom_inv,
      Mor.seq_aid]⟩

def TrackIsoOf (a : X.Hom Y) (h : ∀ v, (a.app v).IsIso) : X.Iso Y :=
  ⟨fun v => (h v).iso,a.natural⟩

variable [Abel C]

/-- A diamond X ⇢ O with two witnesses. -/
def Glint (X O Y Z : Track E C) : Prop :=
  ∃ (a : O.Hom X) (b : O.Hom Y) (c : X.Hom Z) (d : Y.Hom Z),
    ∀ v, Diamond (a.app v) (b.app v) (c.app v) (d.app v)

namespace Glint
variable {O : Track E C}

lemma replace (h : Glint X O Y Z) {Y' Z'} (j : Y.Iso Y') (k : Z.Iso Z') :
    Glint X O Y' Z' := by
  obtain ⟨a,b,c,d,h⟩ := h
  exact ⟨a, chain b j.hom, chain c k.hom, chain (backIso j).hom (chain d k.hom),
    fun v => (h v).replace (j.app v) (k.app v)⟩

lemma bounce (h : Glint X O Y Y) : X.Bounce O Y := by
  obtain ⟨a,b,c,d,h⟩ := h
  exact ⟨a,b,c,⟨fun _ => - d.app _,fun _ => by rw [Mor.seq_neg, d.natural, Mor.neg_seq]⟩,h⟩

lemma length [Measured C] (h : Glint X O Y Y) (v : V) :
    len C (O.obj v) = len C (X.obj v) := by
  obtain ⟨_,_,_,_,h⟩ := h.bounce
  have eq := (len C).add (h v)
  rw [Length.bip] at eq
  exact add_right_cancel eq.symm

end Glint
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
