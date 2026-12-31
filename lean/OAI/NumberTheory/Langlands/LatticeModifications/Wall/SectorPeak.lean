module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PeakPayload
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan.Glider
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Volume
public import OAI.NumberTheory.Langlands.LatticeModifications.Vol.Series
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Weight
public import OAI.NumberTheory.Langlands.AG.Cup.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.BatanAPI

/-!
# Peak over another calibrated stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space GD _root_.CategoryTheory Vol

variable {R : Roster} {S : Shape R}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
variable [ChartChow R.k] [Good (pt R.k)] [ChernAPI R.k]
  [ChainOrientation R.p R.k R.n R.E]

def Shape.Batan.eaves (B : S.Batan) (f : Fan S) : PowerSeries (RA S.arena) :=
  widthSeries S.panelDim f.speed
    (fun i => (segreDual (B.E i)).map RA.of.toRingHom)

/-- Suppose `y` over raw shows an exhibit of `α` over the arena, via a
middle stage `X` over trim carrying an equivariant line `x` of underlying
Chern class pulled back from `b`. Extend by the peak fibre and its line
of price `ξ`. The mass at `x+jξ` is given by the Segre expansion
`seriesCap`. -/
structure Fan.Glider.SectorPeak {f : Fan S} (K : f.Glider) : Prop where
  cup {l : ℕ} [NeZero l] (h : S.Fits 1 l)
      (pos : ∀ i, 0 < S.panelDim i)
      {Z X Y : Space R.k} {t : Z ⟶ S.arena}
      {w : X ⟶ Z} {g : X ⟶ S.trim 1} (sq : IsPullback g w (S.leave 1) t)
      {u : Y ⟶ X} {p : Y ⟶ S.atlas l} (s : IsPullback p u (S.bridge h) g)
      (cz : PerfectQP Z) {d : ℕ} (hd : DimLE Z d) (ht : PQPProper t)

      {G : GD X} {H : GD Y}
      {F : G.Map (S.street 1) g} {P : H.Map (S.gd l) p}
      (cF : Cup.Cart F) (cP : Cup.Cart P)
      (U : H.Map G u) (e : P.arr ≫ (S.bridgeMap h).arr = U.arr ≫ F.arr)
      (x : G.lineR)
      (b : RA Z) (hb : G.stain x = RA.pull w b)
      (α : Op t) (ha : α.HasDegree ((S.dim : ℤ) - d))
      {n : ℤ} (hn : n = S.overhead l + d) (y : ECy Y n)
      (hy : ECy.eval (𝟙 _) y =
        ((S.atlasOp l).thenAs (α.base (s.paste_vert sq).flip)
          (show p ≫ _ = toPt Y from rfl)).eval (ptClass _))
      {n' : ℤ} (hn' : n' = n + S.dim)
      (B : S.Batan) {j : ℝ} (hj : 0 ≤ j) :
    let V := P.trans (S.forgetMap h.le)
    let act := K.sky V
    let bill := linePull act.map (linePull U x) + j • K.tip V
    bill ∈ Cup.port act.gd →
      (S.rawDegree l).cup.app act.gd (prod.fst ≫ p) (List.replicate (d + S.dim) bill)
        (ECy.cap (f.payload.op.base (prod.isPullback Y f.land).flip) n' y)
        / (d + S.dim).factorial =
      RA.area S.arenaOrient
        (RA.integral α (seriesCap S.dim d b ((B.eaves f).map (RA.pull t).toRingHom) j))

class Shape.SectorPeakAPI (S : Shape R) : Prop where
  sector (f : Fan S) : ∃ K : f.Glider, K.Valid ∧ K.SectorPeak

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
