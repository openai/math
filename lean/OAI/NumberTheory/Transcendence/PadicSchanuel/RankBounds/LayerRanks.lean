module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.FilteredTests
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalJets.ResidueFields
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank bounds for individual filtration layers

Each filtered test has upper or lower bounds on submatrix ranks over the
relevant residue fields. These estimates bound the lengths of restricted
filtrations through the rank contributions of the individual layers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open PolyAction OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

namespace RankBounds

/-- Rank on the rows with grade higher than `k`. -/
def rankAboveDegree {I J F : Type*} [Field F] [Fintype J]
    (deg : I → ℕ) (k : ℕ) (A : Matrix I J F) : ℕ :=
  (A.submatrix (Subtype.val : {i // k < deg i} → I) id).rank

/-- Three evaluations: active and dormant to get lower bounds on
length; for upper bounds we get to drop the dormant charges and
need only an active test on an intermediate field. -/
inductive Slot
| flare
| fog
| window
deriving DecidableEq

def Slot.lower : Slot → Bool
  | .flare | .fog => true
  | .window => false

def Slot.active : Slot → Bool
  | .flare | .window => true
  | .fog => false

end RankBounds

namespace FilteredTestSystem

open RankBounds

/-- Want a *lower* bound on length: thus an *upper* bound on rank. -/
def Test.lower : Test → Bool
  | .PI | .VB | .XTVout | .G | .VQ | .PcTN => true
  | .Pc | .XTV | .I | .V | .B | .Top => false

variable (r : FilteredTestSystem)

/-- Here `i` (`< R`) corresponds to jet order (inclusive).
`C` for coordinates in the flag basis. -/
def rank {F : Type*} [Field F] (t : Test) (i : ℕ) (C : Matrix r.Wire r.Wire F) : ℕ :=
  rankAboveDegree r.shape.grade (r.R - 1 - i) (C * r.mat t F)

/-- Count polynomial wires high enough to trigger a charge. -/
def pinCount (k : ℕ) : ℝ :=
  Fintype.card {j : r.shape.Pin // k < r.shape.grade (r.pin j)}

/-- ... the constant wire. -/
def constCount (k : ℕ) : ℝ :=
  if k < r.d then 1 else 0

/-- ... and outputs. -/
def outCount (k : ℕ) : ℝ :=
  Fintype.card {j : r.shape.Out // k < r.shape.grade (.inl j)}

/-- Rank targets. Think:
* p, c, o: intrinsic row charges;
* x, t: widths (number of possible jets, in the sense of dimension);
* ε: how much X width could be missing under ideal generation by
  equations.
`Pc` on its own has a target of a full active charge at every
layer, whether c is 0 or 1. -/
def bound (active : Bool) (test : Test) (i : ℕ) : ℝ :=
  let k := r.R - 1 - i
  let p := r.pinCount k
  let c := r.constCount k
  let o := r.outCount k
  let a : ℝ := if active then 1 else 0
  let x : ℝ := Fintype.card (Mon (Fin r.n ⊕ Fin r.n) i)
  let t := (i : ℝ) + 1
  let ε : ℝ := Fintype.card (Mon (Fin (r.h - 1)) i)
  match test with
  | .PI => p + a * x
  | .I => a * (x - ε)
  | .VB | .V | .B | .VQ => a * t
  | .Pc => a
  | .PcTN => c + a * t
  | .XTV => a * (x + 2 * t - 1)
  | .XTVout => o
  | .G => p + a * (x + t - 1)
  | .Top => p + o

/-- The cell bounds needed on one matrix. -/
def TraceRankBounds {F : Type*} [Field F] (arc : Bool) (slot : Slot) (C : Matrix r.Wire r.Wire F) :
    Prop :=
  ∀ t : Test, t ≠ .Top → t.arc = arc → t.lower = slot.lower → ∀ i < r.R,
    if t.lower then (r.rank t i C : ℝ) ≤ r.bound slot.active t i
    else r.bound slot.active t i ≤ (r.rank t i C : ℝ)

/-- All the cells, for a pair of frames of reference (`false`:
common, `true`: arc). The length interface will have growth
conditions ensuring the entries reduce meaningfully.
`Top` doesn't need to be tested. -/
def ResidueTraceRankBounds {ι : Type*} {u : Ultrafilter ι} (K S : LogScale u)
    (C : Bool → Matrix r.Wire r.Wire (UltraGerm u ℂ)) : Prop :=
  ∀ arc, r.TraceRankBounds arc .flare ((C arc).map (LocalJets.moderatePlace K).eval) ∧
    r.TraceRankBounds arc .fog ((C arc).map (LocalJets.subexponentialPlace S).eval) ∧
    (arc = false → r.TraceRankBounds arc .window ((C arc).map (LocalJets.moderatePlace S).eval))

end FilteredTestSystem

namespace RankBounds

/-- Numerical condition making the targets sharp enough.

The polynomial space has dimension `q`. Per dimension we can
afford an O(d) loss; the cell charge comparison will gain a
positive multiple of R. There's also a Hilbert-function cost, at
most `R^h` *total*, hence bounded per dimension if we hold R/d
fixed. `η` is the thermal activity floor. -/
def DegreesSeparated (η : ℝ) (n d R : ℕ) : Prop :=
  ∀ h : ℕ, 0 < h → h ≤ n →
    let q : ℝ := Fintype.card (Mon (Fin h) d)
    q * 12 * d + (R : ℝ) ^ h < q * η * R

/-- The two degrees can be chosen once we have a positive floor. -/
def ExistsSeparatedDegrees : Prop :=
  ∀ {η : ℝ}, 0 < η → ∀ n : ℕ, ∃ d R, 0 < d ∧ d < R ∧ DegreesSeparated η n d R

end RankBounds

end OAI.NumberTheory.Transcendence.PadicSchanuel
