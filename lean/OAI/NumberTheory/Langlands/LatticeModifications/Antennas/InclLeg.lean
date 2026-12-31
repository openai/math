module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Replica
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Plain
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryReceipt
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slider

/-! # Incl wing and prerequisites -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open PIT Probe Emission Supply

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
variable {F : Face} {m n : S.Records}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}

section
variable (x U F m n)

/-- Matched dial, literal same ticks. -/
abbrev InclDial :=
  Replica (M := x.machine m) (x.machine n).R (bill x U F m).edict (bill x U F n).edict (σ := σ)

abbrev Includes :=
  Hedge.Includes (M := x.machine m) (R := (x.machine n).R)
    (x.garden U F m) (x.garden U F n)

/-- Transfer the physical stamp. -/
abbrev stamp : Stamp (x.machine n) := (bill x U F m).stamp.transfer (x.machine n).R

end

/-- An Incl leg. The transferred stamp need only be placed for
seeds in the old image; thus overridden readings and comparison
can be made exactly there. -/
structure InclLeg (α : house x U F m ⟶ house x U F n) : Prop where
  inc : Includes x U F m n
  linked : Linked α inc.graph
  setup : (bill x U F m).Setup
  atLeft {σ : Type} [Fintype σ] {d} {s : Lab.Stencil σ F}
    (a : Dial x U F m d s) :
    (Abacus.mk (bill x U F m).stamp a.ruler).Valid (bill x U F m) s 1 (.id _)
  scaled : (stamp x U F m n).Scaled (bill x U F n).edict.st 1

namespace InclLeg

variable {α : house x U F m ⟶ house x U F n}
variable (g : InclLeg α) (l : InclDial x U F m n d s)

lemma slider :
    Slider (M := x.machine m) (R := (x.machine n).R)
      (bill x U F m) (bill x U F n) (.id _)
      (g.inc.seeds F.plainHead.eff)
      (Abacus.mk (bill x U F m).stamp l.src.ruler)
      (Abacus.mk (stamp x U F m n) l.tgt.ruler) where
  toSkid := Playbill.skid (M := x.machine m) (R := (x.machine n).R)
    (C := (bill x U F n)) (.id _) g.setup g.inc.slated (.id _) (fun _ => rfl)
  stamp := rfl
  reel := l.twin.toTwin
  tag _ := rfl

lemma placed :
    (Abacus.mk (stamp x U F m n) l.tgt.ruler).Placed (bill x U F n) 1
      (g.inc.seeds F.plainHead.eff) :=
  (g.slider l).placed ((g.atLeft l.src).loaded g.setup)
    rfl g.inc.kit one_pos g.scaled

end InclLeg

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
