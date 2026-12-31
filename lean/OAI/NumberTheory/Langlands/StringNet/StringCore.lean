module

public import OAI.NumberTheory.Langlands.TensorCoherence
import OAI.NumberTheory.Langlands.Ctx.Coherence
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# String diagrams with named wires: execution paths

An elementary way of working with string diagrams in symmetric monoidal categories
without strictifying or choosing normal forms. We annotate *every wire segment*
(input or output port of a box; external input or output) with an ID; connections
use matching IDs. We show the arrow denoted by a term is determined by:

* its input/output
* the multiset of boxes

provided all wire IDs are fresh at their production (external input or box output).
This lets a tactic certify equality cheaply, as it suffices to provide IDs and a
matching of boxes.

Here we define execution paths (run one box at a time) and show they are closed
under composition and tensor. The main theorem is in another file.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.StringNet

open scoped Ac
open Ctx Ctx.Iso

structure Edge (C : Ac) where
  tag : ℕ
  obj : C

abbrev State (C : Ac) := Ctx (Edge C)

variable {C : Ac} [Tensor C]

abbrev val (X : State C) := X.eval Edge.obj
abbrev move {X Y : State C} (e : Iso X Y) : Mor (val X) (val Y) := (e.coh Edge.obj).hom

structure Gate (C : Ac) [Tensor C] where
  src : State C
  tgt : State C
  run : Mor (val src) (val tgt)

/-- A path denoting a morphism, running the given list of gates.
Before each gate, rearrange so the gate acts at the left of the tensor. -/
inductive Path : List (Gate C) → (X Y : State C) → Mor (val X) (val Y) → Prop
  | pure {X Y : State C} (e : Iso X Y) : Path [] X Y (move e)
  | cons {X R Y : State C} {l : List (Gate C)} (g : Gate C) (e : Iso X (g.src.pair R))
      {f : Mor (val (g.tgt.pair R)) (val Y)} (p : Path l (g.tgt.pair R) Y f) :
      Path (g :: l) X Y (move e ≫ₐ g.run ▷ₐ val R ≫ₐ f)

variable {X Y Z W : State C} {l m : List (Gate C)} {f : Mor (val X) (val Y)}

theorem move_trans (e : Iso X Y) (d : Iso Y Z) : move (e.trans d) = move e ≫ₐ move d := by
  rw [move, coh_trans]; rfl

theorem move_refl (X : State C) : move (.refl X) = aid _ := by
  rw [move, coh_refl]; rfl

theorem move_pair (e : Iso X Y) (d : Iso Z W) :
    move (e.pair d) = move e ⊗ₐ move d := by
  rw [move, coh_pair]; rfl

namespace Path

theorem pull (p : Path l X Y f) (e : Iso Z X) : Path l Z Y (move e ≫ₐ f) := by
  cases p with
  | pure d =>
    rw [← move_trans]
    exact pure _
  | cons g d p =>
    rw [← Mor.seq_assoc, ← move_trans]
    exact cons g _ p

theorem seq {h : Mor (val Y) (val Z)}
    (p : Path l X Y f) (q : Path m Y Z h) : Path (l ++ m) X Z (f ≫ₐ h) := by
  induction p with
  | pure e => exact q.pull e
  | cons g e _ ih =>
    rw [Mor.seq_assoc, Mor.seq_assoc]
    exact cons g e (ih q)

theorem wr (p : Path l X Y f) (Z : State C) :
    Path l (X.pair Z) (Y.pair Z) (f ▷ₐ val Z) := by
  induction p with
  | pure e =>
    rw [← move_refl Z, ← move_pair]
    exact pure _
  | @cons X R Y l g e a _ ih =>
    have p := cons g ((e.pair (.refl Z)).trans (.assoc g.src R Z))
      (ih.pull (assoc g.tgt R Z).symm)
    rw [move_trans, move_pair, move_refl] at p
    unfold move at p
    rw [coh_symm, coh_assoc, coh_assoc, IsoA.symm_hom] at p
    have slide :
        (tAssoc _ _ _).hom ≫ₐ g.run ▷ₐ val (R.pair Z) =
          (g.run ▷ₐ val R) ▷ₐ val Z ≫ₐ (tAssoc _ _ _).hom := by
      rw [tAssoc_nat, tMap_aid]
    rw [Mor.seq_assoc, raₐ% slide, IsoA.hom_inv_seq] at p
    rw [wr_seq, wr_seq]
    exact p

theorem wl (p : Path l X Y f) (Z : State C) :
    Path l (Z.pair X) (Z.pair Y) (val Z ◁ₐ f) := by
  have q := ((p.wr Z).seq (pure (.braid Y Z))).pull (.braid Z X)
  unfold move at q
  rw [List.append_nil, coh_braid, coh_braid, tBraid_nat, ← Mor.seq_assoc,
    tSymmetry, Mor.aid_seq] at q
  exact q

theorem tensor {h : Mor (val Z) (val W)}
    (p : Path l X Y f) (q : Path m Z W h) :
    Path (l ++ m) (X.pair Z) (Y.pair W) (f ⊗ₐ h) := by
  rw [← wr_seq_wl]
  exact (p.wr Z).seq (q.wl Y)

theorem gate (g : Gate C) : Path [g] g.src g.tgt g.run := by
  have p := cons g (runit _).symm (pure (.runit _))
  unfold move at p
  rw [coh_symm, coh_runit, coh_runit, IsoA.symm_hom, tRUnit_nat, IsoA.inv_hom_seq] at p
  exact p

end Path

/-- A state contains distinct labels. -/
def Distinct {C : Ac} (X : State C) := Function.Injective X.lab

def Apart {C : Ac} (X Y : State C) := ∀ i j, X.lab i ≠ Y.lab j

/-- Produced labels are all distinct (no collisions). -/
structure Fresh (X : State C) (l : List (Gate C)) : Prop where
  start : Distinct X
  each : ∀ g ∈ l, Distinct g.tgt
  separates : ∀ g ∈ l, Apart X g.tgt
  pairwise : l.Pairwise (fun g h => Apart g.tgt h.tgt)

end OAI.NumberTheory.Langlands.StringNet
