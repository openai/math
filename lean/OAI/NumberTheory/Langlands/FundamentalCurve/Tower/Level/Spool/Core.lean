module

public import OAI.NumberTheory.Langlands.LScalar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MeterForm
import OAI.NumberTheory.Langlands.LWireBasic

/-!
# Spools: horizontal bundles identified with wires

Tensoring two wires inside horizontal arithmetic involves re-identification by
an isomorphism. A spool remembers its chosen identification. Thus its bundle
and tag can both tensor strictly, and a tensor of arrows sends strictly
to a tensor of arrows. This will help with amplifications and display on
the pool.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

@[expose] public section

structure Spool (L : T.Level) where
  h : L.H.Bundle
  tag : B.R.NG
  link : IsoA h.inB (L.wire tag).inB

namespace Spool

def hard (L : T.Level) (X : B.R.NG) : L.Spool := ⟨_,X,.refl _⟩

variable {L : T.Level} (X Y : L.Spool)

abbrev gen := X.h.gen

def tensor : L.Spool :=
  ⟨X.h.tensor Y.h, X.tag ⊗ₒ Y.tag, (X.link.tensor Y.link).trans (L.wireMul _ _)⟩

abbrev End := L.H.End L.scalarHom X.gen

abbrev Pos := 0 < X.h.rank

lemma Pos.tensor {X Y : L.Spool} (hx : X.Pos) (hy : Y.Pos) : (X.tensor Y).Pos :=
  (mul_pos hx hy).trans_eq (L.H.rank_tensor X.gen Y.gen).symm

abbrev wr : X.End →ₐ[B.k] (X.tensor Y).End := KEnd.left _ _ _
abbrev wl : Y.End →ₐ[B.k] (X.tensor Y).End := KEnd.right _ _ _
abbrev conj (e : IsoA X.gen Y.gen) : X.End →ₐ[B.k] Y.End := (KEnd.conj _ e).toAlgHom

def e : IsoA X.gen (L.wire X.tag).gen := L.H.gen.iso X.link

def encode (f : Mor X.gen Y.gen) : Mor (L.wire X.tag).gen (L.wire Y.tag).gen :=
  X.e.inv ≫ₐ f ≫ₐ Y.e.hom

def decode (f : Mor (L.wire X.tag).gen (L.wire Y.tag).gen) : Mor X.gen Y.gen :=
  X.e.hom ≫ₐ f ≫ₐ Y.e.inv

/-- Display a generic arrow on tags. -/
def send (f : Mor X.gen Y.gen) : Mor X.tag Y.tag :=
  L.liftArrow (X.encode Y f)

/-- Pull back a tag arrow; useful when the tag arrow is rational. -/
def recv (f : Mor X.tag Y.tag) : Mor X.gen Y.gen :=
  X.decode Y (L.downArrow f)

lemma decode_encode (f) : X.decode Y (X.encode Y f) = f := by
  simp [encode, decode, Mor.seq_assoc]

lemma encode_decode (f) : X.encode Y (X.decode Y f) = f := by
  simp [encode, decode, Mor.seq_assoc]

lemma recv_send (f) : X.recv Y (X.send Y f) = f := by
  rw [send, recv, L.down_liftArrow, decode_encode]

lemma send_injective : Function.Injective (X.send Y) :=
  Function.LeftInverse.injective (X.recv_send Y)

lemma send_recv {f} (hf : L.WireRat f) : X.send Y (X.recv Y f) = f := by
  rw [send, recv, encode_decode, hf.lift_down]

set_option backward.isDefEq.respectTransparency.types false in
lemma send_hard (X Y : B.R.NG) (f) :
    (hard L X).send (hard L Y) f = L.liftArrow (X := X) (Y := Y) f := by
  simp [send, hard, encode, e]
  erw [L.H.gen.map_aid,L.H.gen.map_aid,Mor.seq_aid,Mor.aid_seq]

lemma send_zero : X.send Y 0 = 0 := by
  rw [send, encode]
  simp [L.liftArrow_zero]

lemma send_aid : X.send X (aid X.gen) = aid X.tag := by
  rw [send, encode, Mor.aid_seq, X.e.inv_hom, L.liftArrow_aid]

lemma send_add (f g) : X.send Y (f + g) = X.send Y f + X.send Y g := by
  rw [send, send, send, ← L.liftArrow_add]
  simp [encode, Mor.add_seq, Mor.seq_add]

lemma send_sub (f g) : X.send Y (f - g) = X.send Y f - X.send Y g :=
  map_sub (show Mor X.gen Y.gen →+ Mor X.tag Y.tag from
    ⟨⟨X.send Y,X.send_zero Y⟩,X.send_add Y⟩) f g

lemma send_seq (Z : L.Spool) (f g) :
    X.send Z (f ≫ₐ g) = X.send Y f ≫ₐ Y.send Z g := by
  unfold send
  rw [← L.liftArrow_seq]
  simp [encode, Mor.seq_assoc]

def sendIso (i : IsoA X.gen Y.gen) : IsoA X.tag Y.tag where
  hom := X.send Y i.hom
  inv := Y.send X i.inv
  hom_inv := by rw [← send_seq, i.hom_inv, send_aid]
  inv_hom := by rw [← send_seq, i.inv_hom, send_aid]

lemma e_tensor :
    (X.tensor Y).e =
      (X.e.tensor Y.e).trans (L.H.gen.iso (L.wireMul X.tag Y.tag)) := by
  apply IsoA.ext
  have h : L.H.gen.map (X.link.hom ⊗ₐ Y.link.hom) =
      X.e.hom ⊗ₐ Y.e.hom :=
    Arith.Bundle.map_tensor X.h Y.h (L.wire X.tag) (L.wire Y.tag)
      X.link.hom Y.link.hom
  change L.H.gen.map ((X.link.hom ⊗ₐ Y.link.hom) ≫ₐ (L.wireMul _ _).hom) = _
  erw [L.H.gen.map_seq,h]
  rfl

lemma encode_tensor (X' Y' : L.Spool) (f g) :
    (X.tensor X').encode (Y.tensor Y') (f ⊗ₐ g) =
      L.wireTensor (X.encode Y f) (X'.encode Y' g) := by
  erw [encode,e_tensor,e_tensor]
  unfold wireTensor encode
  erw [tMap_seq X.e.inv _ X'.e.inv, tMap_seq f _ g]
  rw [IsoA.trans_inv,IsoA.trans_hom]
  erw [Mor.seq_assoc _ (X.e.tensor X'.e).inv]
  erw [Mor.seq_assoc (X.e.inv ⊗ₐ X'.e.inv) (f ⊗ₐ g ≫ₐ _) _, Mor.seq_assoc (f ⊗ₐ g)]
  rfl

lemma send_tensor (X' Y' : L.Spool) (f g) :
    (X.tensor X').send (Y.tensor Y') (f ⊗ₐ g) = X.send Y f ⊗ₐ X'.send Y' g := by
  erw [send,encode_tensor]
  exact L.liftArrow_tensor _ _

lemma send_wr (Z : L.Spool) (f) :
    (X.tensor Z).send (Y.tensor Z) (f ▷ₐ Z.gen) = X.send Y f ▷ₐ Z.tag := by
  have h := X.send_tensor Y Z Z f (aid _)
  rw [Z.send_aid] at h
  exact h

lemma send_wl (Z : L.Spool) (f) :
    (Z.tensor X).send (Z.tensor Y) (Z.gen ◁ₐ f) = Z.tag ◁ₐ X.send Y f := by
  have h := Z.send_tensor Z X Y (aid _) f
  rw [Z.send_aid] at h
  exact h

end Spool
end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
