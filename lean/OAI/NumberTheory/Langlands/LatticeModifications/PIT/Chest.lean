module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MixerLamp
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SingletonMix
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.Seam

/-!
# Chests for carrying prices to an aggregate

A chest is a biproduct of (cell, auxiliary battery) pairs,
with specified passive cable. Carry families of lamp cuts into
the chest: a lattice homomorphism. Gap costs sum weighted by
auxiliary ranks. Maps carrying cell maps intertwine pushes and
pulls exactly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

variable {B : Bench} {J : Type} [Fintype J]

structure Chest (B : Bench) (X D : J → B.N) (x : B.N) where
  cable : Cable (fun j => X j ⊗ₒ D j) x

namespace Chest

variable {X Y D : J → B.N} {x y : B.N}

def bp (X D : J → B.N) : Chest B X D (bipro (fun j => X j ⊗ₒ D j)) :=
  ⟨Cable.bp _⟩

variable (a : Chest B X D x) (b : Chest B Y D y) (p : Lamp B)

abbrev eye := a.cable.map p.eval

def carry (U : ∀ j, p.Cut (X j)) : p.Cut x :=
  (a.eye p).cut fun j => p.wr (U j) (D j)

def Signal (f : ∀ j, Mor (p.eval (X j)) (p.eval (Y j))) (g : Mor (p.eval x) (p.eval y)) :=
  ∀ j, (a.eye p).incl j ≫ₐ g =
    p.eye.active.wr (f j) (D j) ≫ₐ (b.eye p).incl j

variable {p} (k : p.Full)

include k

private theorem glow (w : p.eye.Power) (U) :
    (p.coil w D (a.eye p)).Cut U (a.carry p U) := by
  exact k.bright.coil_cut ..

theorem top : a.carry p (fun _ => ⊤) = ⊤ := by
  obtain ⟨w⟩ := k.runs
  exact (a.glow k w _).eq (Fuse.Seam.top_cut _)

theorem inf (U V : ∀ j, p.Cut (X j)) :
    a.carry p (fun j => U j ⊓ V j) = a.carry p U ⊓ a.carry p V := by
  obtain ⟨w⟩ := k.runs
  exact (a.glow k w _).eq ((a.glow k w _).inf (a.glow k w _))

theorem finset_inf {L : Type} (s : Finset L) (U : L → ∀ j, p.Cut (X j)) :
    a.carry p (fun j => s.inf fun l => U l j) = s.inf fun l => a.carry p (U l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.inf_empty] using a.top k
  | @insert l s _ ih => simp only [Finset.inf_insert,a.inf k,ih]

theorem bot : a.carry p (fun _ => ⊥) = ⊥ := by
  obtain ⟨w⟩ := k.runs
  exact (a.glow k w _).eq (Fuse.Seam.bot_cut _)

theorem sup (U V : ∀ j, p.Cut (X j)) :
    a.carry p (fun j => U j ⊔ V j) = a.carry p U ⊔ a.carry p V := by
  obtain ⟨w⟩ := k.runs
  exact (a.glow k w _).eq ((a.glow k w _).sup (a.glow k w _))

theorem finset_sup {L : Type} (s : Finset L) (U : L → ∀ j, p.Cut (X j)) :
    a.carry p (fun j => s.sup fun l => U l j) = s.sup fun l => a.carry p (U l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using a.bot k
  | @insert l s _ ih => simp only [Finset.sup_insert,a.sup k,ih]

theorem gap (U V) :
    p.gap (a.carry p U) (a.carry p V) =
      ∑ j, p.gap (U j) (V j) * B.rank (D j) := by
  obtain ⟨w⟩ := k.runs
  exact k.mix_gap (a.glow k w U) (a.glow k w V)

variable {a b}

theorem Signal.push {f g} (h : a.Signal b p f g) (U) :
    g.push (a.carry p U) = b.carry p (fun j => (f j).push (U j)) := by
  obtain ⟨w⟩ := k.runs
  exact (((Lamp.coil_arrow w ..).mpr h).push (a.glow k w U)).eq (b.glow k w _)

theorem Signal.pull {f g} (h : a.Signal b p f g) (V) :
    g.pull (b.carry p V) = a.carry p (fun j => (f j).pull (V j)) := by
  obtain ⟨w⟩ := k.runs
  exact (((Lamp.coil_arrow w ..).mpr h).pull (b.glow k w V)).eq (a.glow k w _)

omit k
variable (a b)

theorem compatible {c} (h : p.Compatible c) :
    a.Signal a p (fun j => c.app (p.eval (X j))) (c.app _) := by
  intro j
  rw [← h]
  exact c.natural ((a.eye p).incl j)

/-- Insert passive arrows. -/
def send (f : ∀ j, Mor (X j) (Y j)) :=
  ∑ j, a.cable.proj j ≫ₐ f j ▷ₐ D j ≫ₐ b.cable.incl j

theorem incl_send (f : ∀ j, Mor (X j) (Y j)) (j) :
    a.cable.incl j ≫ₐ a.send b f = f j ▷ₐ D j ≫ₐ b.cable.incl j := by
  simp only [send,Mor.seq_sum,← Mor.seq_assoc (a.cable.incl _)]
  rw [Fintype.sum_eq_single j]
  · rw [a.cable.diag,Mor.aid_seq]
  · intro i h
    rw [a.cable.off (Ne.symm h),Mor.zero_seq]

theorem signal_send (f : ∀ j, Mor (X j) (Y j)) :
    a.Signal b p (fun j => p.eval.map (f j)) (p.eval.map (a.send b f)) := by
  intro j
  change p.eval.map _ ≫ₐ _ = _ ≫ₐ p.eval.map _
  rw [← p.eval.map_seq,a.incl_send,p.eval.map_seq,p.eye.active.wr_passive]

end Chest

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
