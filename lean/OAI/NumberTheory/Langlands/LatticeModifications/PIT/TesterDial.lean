module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
public import OAI.NumberTheory.Langlands.LatticeModifications.Posture
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cable
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire

/-!
# Packet dials

A dial charts a packet using terms (`word`, auxiliary) with an arbitrary indexing,
and even allowing passive iso for auxiliary. It gives a literal biproduct (`cable`)
into the wire of the packet.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

variable {I : Type} (M : Machine I) (i : I) {J K : Type}

/-- Chart a year's packet. -/
structure Dial (p : Pkt (M.N i) Grade) (A : J → Tokens) (X : J → M.N i) where
  idx : J ≃ p.idx
  pos : ∀ j, Posture (p.term (idx j)) (deg (A j)) (X j)

namespace Dial

variable {M i} {p q : Pkt (M.N i) Grade}
variable {A : J → Tokens} {X : J → M.N i}
variable {B : K → Tokens} {Y : K → M.N i}
variable (a : Dial M i p A X) (b : Dial M i q B Y)

@[instance_reducible]
def basic (h : ∀ j, deg (word (p.term j)) = (p.term j).g) :
    Dial M i p (fun j => word (p.term j)) (fun j => (p.term j).aux) where
  idx := .refl _
  pos j := ⟨h j,.refl _⟩

@[instance_reducible]
def reindex (e : K ≃ J) : Dial M i p (A ∘ e) (X ∘ e) where
  idx := { e.trans a.idx with toFun k := a.idx (e k) }
  pos j := a.pos (e j)

@[instance_reducible]
def via {Z : J → M.N i} (e : ∀ j, IsoA (Z j) (X j)) : Dial M i p A Z where
  idx := a.idx
  pos j := (a.pos j).via (e j)

@[instance_reducible]
def mul {C : J × K → Tokens}
    (h : ∀ j k, deg (A j) + deg (B k) = deg (C (j,k))) :
    Dial M i (p.mul q) C (fun jk => X jk.1 ⊗ₒ Y jk.2) where
  idx := { a.idx.prodCongr b.idx with toFun p := (a.idx p.1,b.idx p.2) }
  pos jk := (a.pos jk.1).mul (b.pos jk.2) (h _ _)

theorem wd (j) : word (p.term (a.idx j)) = A j := word_of (a.pos j).deg

def iso (j) : IsoA (M.V i (A j) ⊗ₒ X j) (M.base i (p.term (a.idx j))) :=
  (a.pos j).iso _

def entry (f : Mat (M.R i) (M.bench i).A p q) (j k) :
    (M.bench i).Arr (M.V i (A j) ⊗ₒ X j) (M.V i (B k) ⊗ₒ Y k) :=
  (a.pos j).read (b.pos k) (f.at _ _)

variable [Fintype J] [Fintype K]

def cable : Cable (fun j => M.V i (A j) ⊗ₒ X j) (M.wire i p) :=
  ((Cable.bp _).reindex a.idx).via a.iso

theorem incl (j) :
    a.cable.incl j = (a.iso j).hom ≫ₐ M.into i p (a.idx j) := rfl

theorem proj (j) :
    a.cable.proj j = M.off i p (a.idx j) ≫ₐ (a.iso j).inv := rfl

theorem cell (f : Mat (M.R i) (M.bench i).A p q) (j k) :
    (M.bench i).F.map (a.cable.incl j) ≫ₐ M.fire i f ≫ₐ
      (M.bench i).F.map (b.cable.proj k) = a.entry b f j k := by
  rw [incl, proj, AF.map_seq, AF.map_seq, Mor.seq_assoc,
    ← Mor.seq_assoc (M.fire ..), ← Mor.seq_assoc _ (_ ≫ₐ _), M.fire_cell]
  rfl

end Dial

theorem Machine.orient_posture {x : Atom (M.N i) Grade}
    (h : deg (word x) = x.g) :
    M.orient i x = ((⟨h,.refl _⟩ : Posture x (deg (word x)) x.aux).iso (M.R i)).hom := by
  rw [orient, dite_eq_left h]
  suffices ∀ (g : Grade) (e : g = x.g),
      (tBraid ((M.R i).v g) x.aux).hom ≫ₐ x.aux ◁ₐ
        ((congrArg (M.R i).v e).rec (aid _) :
          Mor ((M.R i).v g) ((M.R i).v x.g)) =
      ((⟨e,.refl _⟩ : Posture x g x.aux).iso (M.R i)).hom from this _ h
  intro g e
  subst g
  rw [Posture.iso_same]
  change _ ≫ₐ _ ◁ₐ aid _ = _ ◁ₐ aid _ ≫ₐ _
  simp

theorem Machine.orient_isIso {x : Atom (M.N i) Grade}
    (h : deg (word x) = x.g) : (M.orient i x).IsIso := by
  rw [orient_posture _ _ h]; apply IsoA.hom_isIso

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
