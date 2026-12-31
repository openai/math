module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan.Jib.Running
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.YachtBake
public import OAI.NumberTheory.Langlands.AG.GD.Action.Turn
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bare
public import OAI.NumberTheory.Langlands.AG.Polish
public import OAI.NumberTheory.Langlands.AG.Edge

/-!
# Nominal yacht calibration
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] {S : Shape R}

def Fan.yachtOp (f : Fan S) : Op (toPt f.yacht) :=
  polishOp R.p (toPt (DirSpace.peak f.w S.sailForms))

abbrev Fan.yachtLoad (f : Fan S) : Payload R.k where
  space := f.yacht
  dim := S.dim
  op := f.yachtOp

def Fan.edgeV (f : Fan S) (i : S.Panel) : (f.yachtEdge i).sheaf.Sec :=
  (WP.edgeLine f.w (DirSpace.O1 S.sailForms) i).pull f.yachtProj

/-- Geometry of the yacht contraction with calibrated orientation. -/
class Shape.RunningAPI (S : Shape R) : Prop where
  exists_running (pos : ∀ i, 0 < S.panelDim i) (f : Fan S) :
    ∃ j : f.Jib, j.V = f.edgeV ∧ j.Running f.yachtOp

namespace Fan.Wrap

variable {f : Fan S} (w : f.Wrap) {l : ℕ} (h : (1:ℕ∞) ≤ l)

abbrev pier : f.yachtLoad.Pier S l where
  space := S.atlas l ×ₛ f.yacht
  gd := (w.hull.whisker (S.forgetMap h)).gd
  base := prod.fst
  actor := (w.hull.whisker (S.forgetMap h)).map
  view := prod.snd

lemma pier_valid : (w.pier h).Valid where
  rect := prod.isPullback ..
  cart := .action _

def pierBill (p g : S.Panel → ℝ) (j : ℝ) : EPicR (w.pier h).gd :=
  EPicR.pull (w.hull.equivariant_whisker (S.forgetMap h)).map (w.hullBill p g j)

end Fan.Wrap

variable [ChartChow R.k] [Good (pt R.k)]

def Fan.Wrap.Calibrated {f : Fan S} (w : f.Wrap) (d : f.Dial) : Prop :=
  ∀ {l : ℕ} [NeZero l] (h : S.Fits 1 l), (S.gd l).Tiled → (w.pier h.le).gd.Tiled →
    ∀ p g j, (w.pier h.le).nominal (w.pierBill h.le p g j) = d.V p g j

/-- Raw-stage nominal gross upon choosing calibrated action and coordinates. -/
class Shape.YachtAPI (S : Shape R) : Prop where
  valid (pos : ∀ i, 0 < S.panelDim i) (f : Fan S) : f.yachtLoad.Valid
  calibrated (pos : ∀ i, 0 < S.panelDim i) (rk : S.RankOne) (f : Fan S) :
    ∃ (w : f.Wrap) (d : f.Dial), w.jib.Running f.yachtOp ∧ w.Calibrated d

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
