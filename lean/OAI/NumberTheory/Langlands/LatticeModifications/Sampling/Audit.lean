module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Ledger
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Diviner
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.TraceBill

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Topology.Langlands

@[expose] public noncomputable section
open AG Space Wall _root_.CategoryTheory MeasureTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [ChartChow R.k]
  {σ : Type} {Y : Deck O σ} {s : Y.special.gd.Pixel}
  {D : Setting R} {r : Reading D O} {d : ℕ} {H : Hasse s d}

/-- Calibration of one multiplicity and ticket in the ledger.
Here z is the starting, selected top cycle. -/
structure Imprint (k : Ledger H r) (z : ECy s.space (S.overhead O.level + d))
    (i : k.ribbon.I) : Prop where
  open_piece : OpenImm (k.ribbon.base i)
  stage : Cup.Stage O.spAct.gd (k.ribbon.piece i).gd
    ((k.ribbon.piece i).inc ≫ Y.special.map)
  dim : DimLE (k.ribbon.piece i).space (S.overhead O.level)
  unit : Fid.Calibration S ((k.ribbon.piece i).inc ≫ Y.special.base)
  reading (y) : S.wingNumber ((k.ribbon.piece i).inc ≫ Y.special.base)
    (ECy.pull (k.ribbon.base i) (k.proper.harvest z)) y = k.mult i
  issue : ∃ (x : RootPt Y.special R.home), ∃ v,
    (k.ribbon.piece i).inc.app v = x.pt ∧ IsTicket r (k.ticket i) x
  vol (x : RootPt Y.special R.home) :
    IsCO x.stabilizer ∧ 0 < R.Haar.real x.stabilizer
  stays (x y : RootPt Y.special R.home) (j : R.JAll) (a) (h) :
    j • x = y.act a h →
    (point x.pt ⊥ ∈ (k.ribbon.piece i).set ↔ point y.pt ⊥ ∈ (k.ribbon.piece i).set)
  orbit (x y : RootPt Y.special R.home) :
    point x.pt ⊥ ∈ (k.ribbon.piece i).set → point y.pt ⊥ ∈ (k.ribbon.piece i).set →
    R.Haar.real x.stabilizer = R.Haar.real y.stabilizer ∧
      ∃ (j : R.JAll), ∃ a h, j • x = y.act a h ∧
        y.event r = (MulOpposite.op j • ·) ⁻¹' x.event r

/-- Cost calibration at any cutting system.
Here using a trace ν of finite mass if comparing the number to cup. -/
structure Audit (k : Ledger H r) : Prop where
  stage : Cup.Stage O.spAct.gd s.gd (s.inc ≫ Y.special.map)
  dim : DimLE s.space (S.overhead O.level + d)
  port : H.line ∈ Cup.port _
  unique : ∃! z : ECy s.space (S.overhead O.level + d), Y.Wet s z
  imprint (z) : Y.Wet s z → ∀ i, Imprint k z i
  cup {ν : D.Trace} : D.Balanced ν →
    (∀ p, 0 ≤ D.weight ν p) ∧
    taxes Y r d s H.line (D.weight ν) (k.integral (D.weight ν)) ∧
    (∀ z : ECy s.space (S.overhead O.level + d), Y.Wet s z →
      (r.rate ν).cup.app s.gd (s.inc ≫ Y.special.map) (List.replicate d H.line) z =
        k.integral (D.weight ν))

end
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
