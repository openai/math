module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge.Seal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Scale
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.DockOrient
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Weight

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape

variable {R : Roster} (S : Shape R)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [MarkerOrientation R.p R.k R.n R.E]
    [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
    [ChartChow R.k] [Good (pt R.k)]
variable {a t m l n : ℕ} {X : Space R.k}

def targetOrient [NeZero l] (t : ℕ) (h : S.Fits m l) (w : X ⟶ S.poles) :
    Op (S.target t h w) :=
  (S.passOrient t m w).thenAs ((S.bridgeOp h).base (S.board_isPullback _ h w).flip)
    (S.board_pass ..)

/-- Lease over the marked singleton pole has canonical cycle class: orient
from the point by the pass to Trim chambers then lift to Raw by bridge. -/
def stampClass [NeZero l] (t : ℕ) (h : S.Fits m l) (w : pt R.k ⟶ S.poles) :
    CH (S.lease t h w) :=
  (S.targetOrient t h w).eval (ptClass _)

/-- Number of rational points of the lease above the given raw ticket. -/
def stampCount (t : ℕ) (h : S.Fits m l) (w : pt R.k ⟶ S.poles)
    (b : Badge S (baseAlg R.k)) : ℕ :=
  Nat.card {d : S.lease t h w (baseAlg R.k) // b.low l = d.val.2}

/-- Calibration criterion. A cycle on a closed raw orbit through a badge is
"one copy" if at some raised level, the singleton marked-pole class pushes
to its pullback times the number of points above that badge. -/
def tablet (f : X ⟶ S.atlas l) (b : Badge S (baseAlg R.k))
    (c : ECy X (S.overhead l)) : Prop :=
  ∃ (_ : NeZero l) (w : pt R.k ⟶ S.poles),
    b.pole = w.app () ∧ ∃ a, S.WithinCores w a ∧
  ∃ (q : Eon) (v : q.Valid S a) (h : (l : ℕ∞) ≤ q.l)
    (d : S.lease q.t v.fits w ⟶ pb (S.forget h) f),
    d ≫ pb.fst .. = pb.snd .. ∧
  ∃ z, ECy.eval (𝟙 _) z = S.stampClass q.t v.fits w ∧
    ECy.push d z =
      (S.stampCount q.t v.fits w b : ℚ) •
      ECy.cap ((S.forgetOp h).base (pb.isPullback ..)) (S.overhead q.l) c

/-- One copy witnessed directly at specified stage. -/
def tabletAt [NeZero l] (f : X ⟶ S.atlas l) (b : Badge S (baseAlg R.k))
    (w : pt R.k ⟶ S.poles) {q : Eon} (v : q.Valid S a)
    (h : (l : ℕ∞) ≤ q.l) (c : ECy X (S.overhead l)) : Prop :=
  ∃ d : S.lease q.t v.fits w ⟶ pb (S.forget h) f,
    d ≫ pb.fst .. = pb.snd .. ∧
  ∃ z, ECy.eval (𝟙 _) z = S.stampClass q.t v.fits w ∧
    ECy.push d z =
      (S.stampCount q.t v.fits w b : ℚ) •
      ECy.cap ((S.forgetOp h).base (pb.isPullback ..)) (S.overhead q.l) c

class TabletLaw : Prop where
  valid {l : ℕ} [NeZero l] {X : Space R.k} {f : X ⟶ S.atlas l} :
    Cup.Thin (S.gd l) (S.overhead l) f →
    IrreducibleSpace X.Pt →
    ∀ (b : Badge S (baseAlg R.k)) (x : X (baseAlg R.k)),
      b.low l = f.app x → (∃ c, S.tablet f b c) ∧
        ∀ c, S.tablet f b c → (S.rawDegree l).mass f c = 1 / R.Haar.real b.stabilizer
  every {l : ℕ} [NeZero l] {X : Space R.k} {f : X ⟶ S.atlas l} :
    Cup.Thin (S.gd l) (S.overhead l) f →
    IrreducibleSpace X.Pt →
    ∀ (b : Badge S (baseAlg R.k)) (x : X (baseAlg R.k)),
      b.low l = f.app x →
    ∀ (w : pt R.k ⟶ S.poles), b.pole = w.app () →
    ∀ {a}, S.WithinCores w a →
    ∀ {q : Eon} (v : q.Valid S a) (h : (l : ℕ∞) ≤ q.l) (c : ECy X (S.overhead l)),
      S.tabletAt f b w v h c ↔ (S.rawDegree l).mass f c = 1 / R.Haar.real b.stabilizer

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
