module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tithe
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallArm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Climate

/-!
# `Fertile` from climate control
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

class ClimeAPI (S : Shape R) : Prop where
  fertile {O : Layer S} {M : Farm O} {d n : ℕ} :
    M.Climate → O.fdim d = n → PureDim M.space (n+1) →
    O.Valid → 0 < O.level → M.special.gd.Tiled → PQPProper M.special.map → M.Fertile d
  rig {A : Ordnance S} : A.Armed → (X : A.Rig) → X.farm.Fertile S.dim

alias Farm.Climate.fertile := ClimeAPI.fertile
alias Ordnance.Armed.fertile := ClimeAPI.rig

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
