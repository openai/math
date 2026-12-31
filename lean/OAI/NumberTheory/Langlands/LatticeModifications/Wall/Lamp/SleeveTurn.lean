module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Raw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Digs
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelTurn

/-!
# Rotation sleeve
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open _root_.CategoryTheory AG Space Ordnance Mint Portico
variable {R : Roster} {S S' : Shape R}

open Filter

variable (R) [ReelBase R]
  [ChowBM R.k] [Biv (Space R.k)] [ReelLegend R]

class SleeveTurn [Subsingleton R.I] : Prop where
  turn {S : Shape R} {q : Eon} {a a' : ℕ} (r : S.Rotor)
    (lo : q.Valid r.dst a)
    {i : R.I} {u v} (h : (r.wheel i).Ahead u v)
    (le : v.length + a ≤ a') :
    ∀ᶠ p : Eon in atTop,
    ∀ (hi : p.Valid S a')
      {A : Ordnance S} {B : Ordnance r.dst} (_ : A.Body) (_ : (mate A B).Body)
      (_ : A.floor ≤ p.l)
      {σ τ : Type} [Finite σ] {d : Dial r.dst σ} {e : Dial S τ}
      {g : Chord (mate A B) σ A τ} (_ : ¬ g.pin)
      {U : Space R.k} {src : U ⟶ (A.trivial (.plain S p.l)).space}
      (P : Arch (A.trivial (.plain S p.l)) (.plain r.dst q.l) B.T src),
      P.Holds A.N B.N → (A.chamber e).Pinches d g.width P →
      P.Hears id (fun c d => r.Halo c d) g.call →
      LiftDoors (fun c d => r.Halo c d) P →
      r.Payload (rawLeft P) (rawRight P) →
      ∃ c : (hi.node i Unit).Roof (lo.node i Unit),
        Digs (B := mate A B) (homeStreet A e hi i Unit) P c
          (fun c d => r.Halo c d) (𝟙 _) id d g
          (fun x y => y.Reads 1 (-(v.map Step.charge).sum) some x (R.keystone q.t)) ∧
        ∀ n (x : r.dst.Scroll i a),
          c.pull (lo.legend i n x) =
            ((R.p : ℚ) ^ wordDim v) • hi.legend i n
              (x.post (bounded.turned _ _ _ u v h.src h.dst le) rfl)
end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
