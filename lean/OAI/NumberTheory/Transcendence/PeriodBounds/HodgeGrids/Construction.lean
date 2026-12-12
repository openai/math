module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Definition
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DigitArithmetic

/-!
# Interface for constructing the Hodge grid

*Arithmetic estimates* §G and *p-adic Schanuel*. The input here from G2 and prior pad results,
`HodgeGridConstruction`, packages numerical estimates; the analytic details are not
needed for the construction. These are all finite, one-arena results
(with uniform coefficients).

Also in this file: interface of the constructor itself.

Following the drafts;
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Grid

open Filter Topology

structure GridRateBounds where
  /-- Multiplier bounding orbit speed in terms of shear speed. -/
  orbit : ℕ → ℝ
  /-- Speed and cost constant. -/
  fee : ℝ
  fee_one : 1 ≤ fee
  /-- Error factor for interpolation. -/
  disk : ℝ → ℝ

variable [Digit]

section

variable {A : Arena} {t : Therm}

abbrev Site (A : Arena) (t : Therm) := ComplexState A t Unit

structure Ready (x : Site A t) : Prop where
  localized : x.Localized
  maxwell : x.Maxwell

def PairLip (x y : Site A t) := ∃ C, OrbitBound (pair x y) C

/-- Normalized comparator output, false for low, true for high. -/
def output (high : Bool) (x y : Site A t) : Site A t :=
  if high then x.normalizedHigh y else x.normalizedLow y

end

/-- Numerical interface. -/
structure HodgeGridConstruction (P : PairGauge) (A : Arena) (t : Therm) (r : GridRateBounds) : Prop where
  shear {I : Type} [Fintype I] [DecidableEq I] {x : I → Site A t} (hx : ∀ i, Ready (x i))
    {C} (h : OrbitBound (StateSpace.cfamily x) C) {i j} (hne : i ≠ j) :
    ShearBound (x i) (x j) C
  orbit {I : Type} [Fintype I] [DecidableEq I] {x : I → Site A t} (hx : ∀ i, Ready (x i))
    {C} (hnn : 0 ≤ C) (h : ∀ i j, ShearBound (x i) (x j) C) :
    OrbitBound (StateSpace.cfamily x) (r.orbit (Nat.card I) * (C + 1))
  shear_self {x : Site A t} (hx : Ready x) :
    ShearBound x x r.fee
  X_self {x : Site A t} (hx : Ready x) :
    P.X x x ≤ r.fee

  out_left {x y z : Site A t} (hx : Ready x) (hy : Ready y) (hz : Ready z)
    {C} (h : ShearBound x z C) (g : ShearBound y z C) (high) :
    ShearBound (output high x y) z (r.fee * C)
  out_right {x y z : Site A t} (hx : Ready x) (hy : Ready y) (hz : Ready z)
    {C} (h : ShearBound z x C) (g : ShearBound z y C) (high) :
    ShearBound z (output high x y) (r.fee * C)

  nonneg {x y : Site A t} (hx : Ready x) (hy : Ready y)
    (h : PairLip x y) : 0 ≤ P.H x y
  parallel {x y x' y' : Site A t} (hx : Ready x) (hy : Ready y) (hx' : Ready x') (hy' : Ready y')
    (h : PairLip x x') (h' : PairLip y y') (high) :
    P.H (output high x y) (output high x' y') ≤ P.H x x' + P.H y y'
  row {x y : Site A t} (hx : Ready x) (hy : Ready y) (h : PairLip x y) :
    P.X (x.normalizedLow y) y ≤ r.fee * (P.H x y + 1)
  diamond {x y : Site A t} (hx : Ready x) (hy : Ready y) (h : PairLip x y)
    {R : ℝ} (hR : 0 < R) :
    let lo := x.normalizedLow y
    let hi := x.normalizedHigh y
    let ε := r.disk R * (P.H x y + 1)
    StateSpace.Interpolates true lo y R ε 1 ∧
    StateSpace.Interpolates true x hi R ε 1 ∧
    StateSpace.Interpolates false lo x R ε 1 ∧
    StateSpace.Interpolates false y hi R ε 1

section

open LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

variable {α : Type} {B : Batch α} {t : Therm}

def Across (P : PairGauge) (B : Batch α) (t : Therm) (r : GridRateBounds) :=
  ∀ i, HodgeGridConstruction P (B.arena i) t r

/-- The margin in transversality. -/
def margin (k : ℝ) :=
  ⌈5 * Real.log k / Real.log Digit.val⌉₊

def enlarged {U : Ultrafilter α} (K : LogScale U) (J : α → Region) (i : α) :=
  (J i).widen (margin (K.height i))

/-- The speed hypothesis for transversality. -/
def JointLocality (K : LogScale B.U) (a b c : ComplexBandFamily B t Unit) :=
  ∃ s, (BandFamily.cfamily ![a,b,c]).Speed K s

variable [Arena.Facts]

/-- Metric comparisons and band retention in transversality. -/
structure Separates (K : LogScale B.U) (a b c : ComplexBand B t Unit) : Prop where
  sq : a.sq b + a.sq c ≤ b.sq c
  restriction {J} : a.Resolved b J → a.Resolved c J →
    (b ⊓ c).Resolved (b ⊔ c) (enlarged K J) ∧
    a.sq b + a.sq c ≤ (b.onBand (enlarged K J)).sq (c.onBand (enlarged K J))

structure Signs (P : PairGauge) (B : Batch α) (K : LogScale B.U) (t : Therm) : Prop where
  /-- Signs are independent of representatives. -/
  iff {a b : ComplexBandFamily B t Unit} {x y} (ha : a.Shows x) (hb : b.Shows y) (positive) :
    x.Signed positive y ↔ a.Interpolation positive b

  /-- The diamond sign assertion, for elliptic energy o(log K). -/
  diamond {a b : ComplexBandFamily B t Unit}
    (ha : a.Good) (hb : b.Good) (hlip : ∀ᶠ i in B.U, PairLip (a i) (b i))
    (h : Tendsto (fun i => B.weight i * P.H (a i) (b i)) B.U (𝓝 0)) :
    (a.obj ⊓ b.obj).Signed true b.obj ∧ a.obj.Signed true (a.obj ⊔ b.obj) ∧
    (a.obj ⊓ b.obj).Signed false a.obj ∧ b.obj.Signed false (a.obj ⊔ b.obj)

  /-- Transversality for positive and negative edges leaving a node. -/
  leaving {a b c : ComplexBandFamily B t Unit} (ha : a.Good) (hb : b.Good) (hc : c.Good)
    (h : JointLocality K a b c)
    (ab : a.obj.Saturated b.obj) (ac : a.obj.Saturated c.obj)
    (pos : a.obj.Signed true b.obj) (neg : a.obj.Signed false c.obj) :
    b.obj ⊓ c.obj = a.obj ∧ Separates K a.obj b.obj c.obj

  /-- Transversality for positive and negative edges entering a node. -/
  entering {a b c : ComplexBandFamily B t Unit} (ha : a.Good) (hb : b.Good) (hc : c.Good)
    (h : JointLocality K a b c)
    (ba : b.obj.Saturated a.obj) (ca : c.obj.Saturated a.obj)
    (pos : b.obj.Signed true a.obj) (neg : c.obj.Signed false a.obj) :
    b.obj ⊔ c.obj = a.obj ∧ Separates K a.obj b.obj c.obj

/-- Cost bound at every index. -/
def Clear (P : PairGauge) (N : ℕ) (W : Square B t) (C : ℝ) :=
  ∀ j : ℤ, -(N:ℤ) < j → j ≤ N → ∀ i, P.X (W.raw (j-1,-(N:ℤ)) i) (W.raw (j,-(N:ℤ)) i) ≤ C

end

open LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

/--
The abstract builder. The scope is arbitrary radices and width parameters.
Select bounds uniformly across all data with the given parameters
(including numerical bounds on coefficients).

* `finish` derives remaining conclusions (including finite resolution)
  for any G.9 grid with a center as specified for the activation.
* `build` produces a grid (including finite resolution) given the path.

This is a conditional theorem; a further module will provide unconditional
results for the actual thermal data and energy density.
-/
class Constructor : Prop extends Arena.Facts where
  signs [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U}
      {P : PairGauge} {r : GridRateBounds} {t : Therm} :
    B.Trace K → Across P B t r → Signs P B K t

  finish [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U}
      {P : PairGauge} {r : GridRateBounds} {t : Therm} {N speeds}
      {W : Square B t} {m z x y} :
    B.Trace K → Across P B t r → RankTwo B P K → Conserves B P K →
    Center m z x y → Core P K N speeds W → Mark W m z x y → Built P K N speeds W

  build [Digit] (w : ℝ) (r : GridRateBounds) (N : ℕ) (pos : 1 ≤ N) (b : Bond) (c : ℝ) :
    ∃ speeds bond bound, ∀ {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U}
      {P : PairGauge} {t : Therm} {m z x y : ComplexBand B t Unit} {path},
      B.Trace K → Across P B t r → RankTwo B P K → Conserves B P K →
      0 < t.width → t.width ≤ w → Center m z x y → Path P K y x b c path →
      ∃ W, Mark W m z x y ∧ HodgeGridData P K N speeds W ∧
        All K N speeds bond W ∧ Clear P N W bound

end OAI.NumberTheory.Transcendence.PeriodBounds.Grid
