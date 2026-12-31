module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reeving
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Loss
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Charge
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Redocking chests

Two realizations of a chest compare. Two maps with the
same entries then correspond. Damage matches, as does
gap between target price and image of source price.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

variable {B : Bench} {p : Lamp B}
variable {I J : Type} [Fintype I] [Fintype J]
variable {X D : I → B.N} {Y E : J → B.N} {x x' y y' : B.N}

namespace Chest

variable (a : Chest B X D x) (b : Chest B Y E y)
variable (a' : Chest B X D x') (b' : Chest B Y E y')

def relay : B.Arr x x' :=
  B.F.map (a.cable.compare a'.cable)

theorem relay_iso : (a.relay a').IsIso :=
  (B.F.iso (a.cable.iso a'.cable)).hom_isIso

theorem relay_monic (p : Lamp B) : (p.eye.map (a.relay a')).Monic := by
  rw [relay,p.eye.map_passive]
  exact (p.eye.eval.iso (a.cable.iso a'.cable)).hom_monic

theorem relay_diag :
    a.grid.Diagonal a'.grid (fun _ => aid _) (a.relay a') := by
  intro i
  change B.F.map _ ≫ₐ B.F.map _ = aid _ ≫ₐ B.F.map _
  rw [Mor.aid_seq, ← B.F.map_seq, Cable.incl_compare]

theorem relay_push (l : p.Full) (U) :
    (p.eye.map (a.relay a')).push (a.carry p U) = a'.carry p U := by
  rw [relay,p.eye.map_passive]
  have h : a.Signal a' p (fun _ => aid _) (p.eye.eval.map (a.cable.compare a'.cable)) := by
    intro i
    change p.eye.eval.map _ ≫ₐ _ = p.eye.active.wr (aid _) _ ≫ₐ p.eye.eval.map _
    rw [← p.eye.eval.map_seq,Cable.incl_compare,Active.wr_aid,Mor.aid_seq]
  simpa only [Mor.aid_push] using h.push l U

def Match (f : B.Arr x y) (g : B.Arr x' y') :=
  ∀ i j, a.grid.cell b.grid f i j = a'.grid.cell b'.grid g i j

namespace Match

variable {a b a' b'} {f : B.Arr x y} {g : B.Arr x' y'} (h : Match a b a' b' f g)
include h

theorem square : f ≫ₐ b.relay b' = a.relay a' ≫ₐ g := by
  apply (a.relay_diag _).square (b.relay_diag _)
  intro i j
  simpa only [Mor.aid_seq,Mor.seq_aid] using h i j

theorem damage (l : p.Good) : p.damage f = p.damage g := by
  rw [← l.damage_seq_iso f (b.relay_iso b'), h.square, l.damage_iso_seq (a.relay_iso _)]

variable (l : p.Full) (U : ∀ i, p.Cut (X i)) (V : ∀ j, p.Cut (Y j))
include l

theorem price :
    (p.eye.map (b.relay b')).push ((p.eye.map f).push (a.carry p U)) =
      (p.eye.map g).push (a'.carry p U) := by
  rw [← Mor.seq_push, ← p.eye.map_seq,h.square,p.eye.map_seq,Mor.seq_push,a.relay_push _ l]

theorem gap :
    p.gap ((p.eye.map f).push (a.carry p U)) (b.carry p V) =
      p.gap ((p.eye.map g).push (a'.carry p U)) (b'.carry p V) := by
  rw [← p.gap_push_monic (b.relay_monic b' p), h.price l,b.relay_push _ l]

theorem gap' :
    p.gap (b.carry p V) ((p.eye.map f).push (a.carry p U)) =
      p.gap (b'.carry p V) ((p.eye.map g).push (a'.carry p U)) := by
  rw [← p.gap_push_monic (b.relay_monic b' p), h.price l,b.relay_push _ l]

end Match
end Chest

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
