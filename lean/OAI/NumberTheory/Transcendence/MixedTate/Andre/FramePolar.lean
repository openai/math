module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Motive
public import OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs

/-!
# Polarizability of each piece
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function Matrix Module

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti Groups

def FramePolar : Prop :=
  ∃ g : Op, g.chi = 1 ∧
    ∀ {X : SP} {i : ℤ} {n : Type} [DecidableEq n] [Fintype n] (r : Frame X i n),
      r.plain.Polarizable g (aTate.linePow (-i))

end OAI.NumberTheory.Transcendence.MixedTate.Andre
