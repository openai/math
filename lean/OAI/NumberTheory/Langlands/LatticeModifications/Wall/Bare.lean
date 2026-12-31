module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Volume
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Weight
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pier
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz
public import OAI.NumberTheory.Langlands.AG.GD.Tile
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Skiff
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmTransfer

/-!
# Nominal bare calibration
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory

variable {R : Roster} {S : Shape R}
variable [ChowBM R.k] [Biv (Space R.k)] {P : Payload R.k}

/-- Horizontal prices on a raw stage. -/
def Payload.Pier.hrz {l : ℕ} (Y : P.Pier S l) (h : (1 : ℕ∞) ≤ l) :
    (S.Panel → ℝ) →ₗ[ℝ] EPicR Y.gd :=
  (EPicR.pull Y.actor).comp ((EPicR.pull (S.forgetMap h)).comp S.widthPrice)

lemma Farm.Skiff.Readout.pull_hrz {O : Layer S} {M : Farm O} {W : M.Skiff P}
    {Y : P.Pier S O.level} (a : W.Readout Y) (h : (1 : ℕ∞) ≤ O.level) (w) :
    EPicR.pull a.actor (Y.hrz h w) = M.hrz w := by
  rw [M.hrz_eq h, Special.pull_low, Payload.Pier.hrz, LinearMap.comp_apply,
    ← EPicR.pull_comp]
  have e : EPicR.pull (a.actor.trans Y.actor) = EPicR.pull M.special.baseMap :=
    pull_eq_of_arr a.base a.arr
  rw [e]; rfl


variable [Orientation R.k] [ChartChow R.k] [Good (Space.pt R.k)]

/-- Normalized nominal gross. -/
def Payload.Pier.nominal {l : ℕ} (Y : P.Pier S l) (x : EPicR Y.gd) : ℝ :=
  (S.rawDegree l).cup.app Y.gd Y.base
    (List.replicate (S.dim + P.dim) x) Y.water / (S.dim + P.dim).factorial

open Payload

class Shape.BareAPI (S : Shape R) : Prop where
  cup {l : ℕ} (h : S.Fits 1 l)
      (ho : S.RankOne) (t : (S.gd l).Tiled) (w) :
    (bare.here S l).nominal ((bare.here S l).hrz h.le w) = S.volume w

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
