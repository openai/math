module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.SleeveTurn
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RotationAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Match.Plain

/-!
# Rotation crossing via Aspect arch

Adapter for Playhouse sessions.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open _root_.CategoryTheory AG Space Ordnance Filter

variable (R : Roster)
  [ChowBM R.k] [Biv (Space R.k)] [ReelBase R] [ReelLegend R]

class CrossTurn [Subsingleton R.I] : Prop where
  turn {S : Shape R} {q : Eon} {a a' : ℕ} (r : S.Rotor)
    (lo : q.Valid r.dst a)
    {i : R.I} {u v} (h : (r.wheel i).Ahead u v)
    (le : v.length + a ≤ a') :
    ∀ᶠ p : Eon in atTop,
    ∀ (hi : p.Valid S a') (rise : (q.l : ℕ∞) ≤ p.l)
      {A : Ordnance S} {B : Ordnance r.dst}
      (_ : A.Body) (_ : (B.usingLabels A.D).Body)
      (_ : A.floor ≤ p.l) (m : r.Match A (B.usingLabels A.D))
      {σ τ : Type} [Finite τ]
      {dA : Dial S σ} {dB : Dial r.dst τ} {f},
      (r.symm.dial dB).Includes dA f →
      ∃ c : (hi.node i Unit).Roof (lo.node i Unit),
        Digs (B := B.usingLabels A.D) (homeStreet A dA hi i Unit)
          (m.aspect (A.trivial (.plain S p.l)) rise) c
          (fun c d => r.Halo c d) (𝟙 _) id dB (r.rollChord A B f)
          (fun x y => y.Reads 1 (-(v.map Step.charge).sum) some x (R.keystone q.t)) ∧
        ∀ n (x : r.dst.Scroll i a),
          c.pull (lo.legend i n x) =
            ((R.p : ℚ) ^ wordDim v) • hi.legend i n
              (x.post (bounded.turned _ _ _ u v h.src h.dst le) rfl)
end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
