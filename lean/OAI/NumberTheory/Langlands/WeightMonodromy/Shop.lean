module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Rated
public import OAI.NumberTheory.Langlands.WeightMonodromy.Picture
public import OAI.NumberTheory.Langlands.EN.Lift.Mixes
public import OAI.NumberTheory.Langlands.Swap
public import OAI.NumberTheory.Langlands.EN.GoodWorld
public import OAI.NumberTheory.Langlands.EN.Physical
public import OAI.NumberTheory.Langlands.LMS.Beam.Beam
public import OAI.NumberTheory.Langlands.Place.Weight
public import OAI.NumberTheory.Langlands.Cp.SenBasic
public import OAI.NumberTheory.Langlands.GField

/-!
# Solar disk construction / finite sensors

Public API at the exit of the seam construction with detector,
padding and Gaussian extension. Over the base number field and a
finite set of measured finite places we get an entropy World with
lift, and a concrete square-model realization at the measured places.
It includes the following service for **all** sensors, simultaneously:

* Take any integral observable `y` on any nonempty finite alphabet,
  with log house bound `L`, giving uniform sampling of a finite residue
  subfield of size `q` at some finite place (not necessarily measured).
* There are generic points corresponding to *indicator sensors* on
  intervals in the log coordinate (minus log square radius).
  They have a height bill with leading coefficient **one**, plus
  overhead logarithmic in inverse interval width.
* At each measured place where the observable is certified in the
  same way, their specialization is exactly described via the concrete
  model as well (subject to width; the residue field size for this
  second certification need not be the same as `q`). Adjacent pieces
  add at the level of generic points even if at some places they fall
  within the width cutoff and the whole doesn't.

Thus broad in the generic space, short or broad locally.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open EN Thread Real

/-- Negative log radius interval, in temperature units. -/
def diskImage (a b : ℝ) : MT.Image :=
  fun x => (Set.Ico a b).indicator (fun _ => 1) x.2

/-- World with concrete probes and a lift into an auxiliary stage. -/
structure Shop (P : GField) (s : Finset (FinPlace P)) where
  W : World finiteKit (FinPlace P)
  good : GoodWorld W
  rate (p) : HasRate (W.geo p) 1
  C : Ac.{0}
  [tensor : Tensor C]
  [rows : Rows C]
  S : LMS.Stage C (fun v : FinPlace P => v.toPlace.weight)
  stable : S.Stable
  F : SGFun finiteKit.groupoid (Row.core C)
  lift : Lift W S F
  isometric : lift.Isometric
  mixes : lift.Mixes
  T (v : FinPlace P) (hv : v ∈ s) : Thermal (Cp v.p)
  rated (v) (hv) : (T v hv).Rated
  input (v) (hv) : Input (T v hv) (W.loc v)
  jensen (v) (hv) : (input v hv).beam.Jensen (lift.loc v)

attribute [instance] Shop.tensor Shop.rows Shop.good

variable {P : GField} {s : Finset (FinPlace P)}

theorem Shop.wt (D : Shop P s) : D.W.wt = fun v => v.toPlace.weight :=
  D.lift.wt

structure SunDisk (D : Shop P s) (emb : ∀ v : FinPlace P, P →+* Cp v.p)
    (A : Lab finiteKit) (y : A → P) (q : ℕ) (L : ℝ) where
  val (a b : ℝ) : State D.W.gen A
  norm {a b : ℝ} (hab : a < b) (hw : b - a ≤ log q) :
    dist (val a b) 0 ^ 2 = b - a
  longitude {a b : ℝ} (hab : a < b) (hw : b - a ≤ log q) :
    lon (val a b) = b - a
  height {a b : ℝ} (hab : a < b) (hw : b - a ≤ log q) :
    D.W.height (val a b) ≤
      ↑((L + 10 ^ 7 * log (4 / min 1 (b - a))) * (exp b - exp a) : ℝ)
  add {a b c : ℝ} (hab : a < b) (hbc : b < c) (hw : c - a ≤ log q) :
    val a c = coneAdd (val a b) (val b c)
  at_place {a b : ℝ} (hab : a < b) (hw : b - a ≤ log q)
      (v) (hv : v ∈ s)
      {k : ℕ} (hy : ResSlot k (fun x => emb v (y x))) (hk : b - a ≤ log k)
      {t : ℝ} (ht : 0 ≤ t) :
    D.W.sun v (dilate t (val a b)) =
      (D.input v hv).ray A 0 (t • diskImage a b) (fun _ x => emb v (y x))

structure Shop.Paid (D : Shop P s) (emb : ∀ v : FinPlace P, P →+* Cp v.p) :
    Prop where
  disk (A : Lab finiteKit) (y : A → P) {L : ℝ} (hL : 0 ≤ L)
      (hy : ∀ x, IsIntegral ℤ (y x))
      (house : ∀ (σ : P →+* ℂ) (x), ‖σ (y x)‖ ≤ exp L)
      {q : ℕ} (v : FinPlace P) (hv : ResSlot q (fun x => emb v (y x))) :
    Nonempty (SunDisk D emb A y q L)
  lens (A : Lab finiteKit) {p} (hp : MT.IsTap p) :
    ∃ x : State D.W.gen A, D.W.height x = 0 ∧
      ∀ v (hv : v ∈ s) {t}, 0 ≤ t →
        D.W.sun v (dilate t x) = (D.input v hv).lens A (t • p)

class ShopAPI : Prop where
  make (P : GField) (s : Finset (FinPlace P))
      (emb : ∀ v : FinPlace P, P →+* Cp v.p)
      (hemb : ∀ v x, ‖emb v x‖ = v.toPlace.abv x) :
    ∃ D : Shop P s, D.Paid emb

end OAI.NumberTheory.Langlands.WeightMonodromy
