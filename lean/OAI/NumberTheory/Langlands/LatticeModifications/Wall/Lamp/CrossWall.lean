module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.SleeveWall
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Swing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hdr.Second
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flame

/-!
# Wall crossing from a fair exchange arch (Roll)

Adapter for Playhouse sessions.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall


namespace Lamp

open _root_.CategoryTheory AG Space Ordnance Mint Portico

variable (R : Roster)
  [ChowBM R.k] [Biv (Space R.k)] [ReelBase R] [ReelLegend R]
  [Crossing R.p R.k R.n R.E] [ChowCharge R.k]

class CrossWall [Subsingleton R.I] : Prop where
  wall {S : Shape R} {r : S.Rattle} (z : r.Hot)
    {A : Ordnance S} {B : Ordnance r.dst}
    (b : A.Body) (b' : (B.usingLabels A.D).Body)
    (exactly : r.Exact A.N)
    {σ τ ρ : Type} [Finite σ] [Finite τ]
    {dA : Dial S σ} {dB : Dial r.dst τ}
    {F : r.Flame A} (ok : F.Ok) {D : Drape F.M} (stamp : D.e = F.stamp z)
    {E : A.Edition ρ} {g f} (peak : F.Meets dA dB E g f)
    {q p : Eon} {a : ℕ} (lo : q.Valid r.dst a) (hi : p.Valid S a)
    (et : q.t = p.t) (em : q.m = p.m) (gap : q.l + 1 ≤ p.l)
    (le : A.floor ≤ p.l) (mi : F.min ≤ p.l)
    {R₀ : r.Roll A F.M (B.usingLabels A.D) p.l q.l} (fair : R₀.Fair F) :
    ∃ c : (F.M.lug.node hi z.i R₀.one_le Unit).Roof (lo.node z.i Unit),
      Digs (B := B.usingLabels A.D)
        (overStreet E F.toHeat hi z.i R₀.one_le Unit) R₀.arch c
        (fun c d => c.g z.i = d.g z.i) (F.M.lug.view hi z.i R₀.one_le Unit).f
        id dB (r.swingChord A B f)
        (fun x y => y.Reads 1 0 some x (R.keystone q.t)) ∧
      ∀ (e : (S.profile z.i).Aux → ℕ) (x : r.dst.Scroll z.i a) n,
        Node.Faces (D.seam hi z.i R₀.one_le Unit) n (c.pull (lo.legend z.i e x))
          ((F.M.lug.view hi z.i R₀.one_le Unit).pull
            (hi.legend z.i e (bounded.act (r.flip z.h) x)))
end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
