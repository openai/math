module

public import OAI.NumberTheory.Langlands.LatticeModifications.WordDim
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Palm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tale
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Halo
public import OAI.NumberTheory.Langlands.LatticeModifications.RotationInject
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.EAPI

/-!
# Palette descent across rotation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space Mint Filter

variable {R : Roster} [ReelBase R] [ChowBM R.k] [Biv (Space R.k)] [ReelLegend R]

variable (R) in
class ReelTurn : Prop where
  turn_palm {S : Shape R} {q : Eon} {a b : ℕ} (r : S.Rotor)
    (lo : q.Valid r.dst a)
    {i : R.I} {u v} (h : (r.wheel i).Ahead u v)
    (le : v.length + a ≤ b) :
    ∀ᶠ p : Eon in atTop, ∀ (hi : p.Valid S b)
      (Y : Node R.k) (high : Y.Map (hi.node i Unit)) (_ : high.Strict)
      {f} (F : GD.Map Y.gd (r.dst.gd q.l) f),
    r.Payload (hi.grounded i high) F →
    ∃ P : lo.Palm hi i (fun c d => r.Halo c d)
          (-(v.map Step.charge).sum) high F,
      ∀ (e : (S.profile i).Aux → ℕ) (x : r.dst.Scroll i a),
        P.low.pull (lo.legend i e x) =
          ((R.p : ℚ) ^ wordDim v) • high.pull (hi.legend i e
            (x.post (bounded.turned _ _ _ u v h.src h.dst le) rfl))

alias Shape.Rotor.turn_palm := ReelTurn.turn_palm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
