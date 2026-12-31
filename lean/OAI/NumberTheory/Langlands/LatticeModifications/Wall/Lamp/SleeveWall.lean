module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Raw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Digs
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.OverTown
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelFace
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.EAPI

/-!
# Wall sleeve
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open _root_.CategoryTheory AG Space Ordnance Mint Portico
variable {R : Roster} {S S' : Shape R}

variable (R) [ReelBase R]
  [ChowBM R.k] [Biv (Space R.k)] [ReelLegend R]
  [Crossing R.p R.k R.n R.E] [ChowCharge R.k]

class SleeveWall [Subsingleton R.I] : Prop where
  wall {S : Shape R} {q p : Eon} {a : ℕ} (r : S.Rattle)
    (lo : q.Valid r.dst a) (hi : p.Valid S a)
    {i : R.I} {t} (h : (r.tip i).info = some t)
    (et : q.t = p.t) (em : q.m = p.m)
    {A : Ordnance S} {B : Ordnance r.dst}
    (b : A.Body) (b' : (mate A B).Body)
    {σ τ} [Finite σ] {d : Dial r.dst σ} {E : A.Edition τ} {H : A.Heat}
    (send : E.Sends H) (hv : H.Valid) (D : Drape H.M)
    {g : Chord (mate A B) σ A τ} (raw : ¬ g.pin)
    (k : 1 ≤ p.l) (le : A.floor ≤ p.l) (mi : H.min ≤ p.l)
    (pol : (H.M.atop k).Polarized) (ls : (H.M.atop k).Loose A.N)
    {U : Space R.k} {src : U ⟶ (H.M.atop k).space}
    (P : Arch (H.M.atop k) (.plain r.dst q.l) B.T src)
    (hold : P.Holds A.N B.N)
    (pin : E.Pinches d g.width P)
    (hear : P.Hears id (fun c d => c.g i = d.g i) g.call)
    (doors : LiftDoors (fun c d => c.g i = d.g i) P)
    (payload : r.Payload h (rawLeft P) (rawRight P) (bead D P)) :
    ∃ c : (H.M.lug.node hi i k Unit).Roof (lo.node i Unit),
      Digs (B := mate A B) (overStreet E H hi i k Unit) P c
        (fun c d => c.g i = d.g i) (H.M.lug.view hi i k Unit).f id d g
        (fun x y => y.Reads 1 0 some x (R.keystone q.t)) ∧
      ∀ (e : (S.profile i).Aux → ℕ) (x : r.dst.Scroll i a) n,
        Node.Faces (D.seam hi i k Unit) n (c.pull (lo.legend i e x))
          ((H.M.lug.view hi i k Unit).pull
            (hi.legend i e (bounded.act (r.flip h) x)))
end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
