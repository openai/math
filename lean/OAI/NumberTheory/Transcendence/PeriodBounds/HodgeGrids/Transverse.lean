module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Construction
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitMeasurements
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.SquareRoots

/-!
# Transversality of complex orientations

*Arithmetic estimates* §G7 including G.8. *p-adic Schanuel* coincidence proof, recording also some
of the intermediate assertions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

section

variable [Digit] {α : Type} {B : Batch α} {t : Therm}

def BandFamily.graph (x y : ComplexBandFamily B t Unit) (p : α → ℂ) : ComplexBandFamily B t Bool :=
  fun i => (x i).graphValue (y i) (p i)

variable [Arena.Facts]

def FullBand.twins (x y : ComplexBand B t Unit) : ComplexBand B t Bool :=
  cfamily (pick x y)

def FullBand.graph (x y : ComplexBand B t Unit) (p : α → ℂ) : ComplexBand B t Bool :=
  (x.twins y).wire (fun i => upper (p i))

end

namespace Grid

/-- Edge data; `side` true means oriented away from a. -/
def cold (side : Bool) {T : Type*} (a b : T) := if side then a else b

/-- Edge data; `side` true means oriented away from a. -/
def hot (side : Bool) {T : Type*} (a b : T) := if side then b else a

/-- Common basis on wires. -/
def frame : Matrix Bool Bool ℂ := .of (fun i j => if i || j then 1 else 0)

namespace Coincidence

section

variable [Digit]

structure Both (g : Matrix Bool Bool ℂ) (n : ℕ) : Prop where
  unit : IsUnit g
  direct : Margin (realify g) n
  labels : Margin (realify (g⁻¹).transpose) n

def Gaussian (n : ℕ) (z : ℂ) :=
  ∃ a b : ℤ, z = (a + b * Complex.I) / (Digit.val : ℂ) ^ n

def Admissible (k : ℝ) (z : ℂ) :=
  ∃ n, (Digit.val : ℝ) ^ n ≤ k ^ 4 ∧ Gaussian n z

structure Prices : Prop where
  basis : Both frame 0
  shear {n z} : Gaussian n z → Both (upper z) n
  enlarged {k z} : 2 ≤ k → Admissible k z → Both (upper z) (margin k)

end

section

variable {α : Type} {U : Ultrafilter α}

def Haze (K : LogScale U) (f h : α → ℂ) :=
  ∃ R, ∀ᶠ i in U, dist (f i) (h i) ≤ R * Real.exp (-(K.height i ^ (3/2:ℝ)))

def Bounded (U : Ultrafilter α) (f : α → ℂ) := ∃ R, ∀ᶠ i in U, ‖f i‖ ≤ R

variable [Digit] {B : Batch α} {t : Therm}

def Safe (K : LogScale U) (p : α → ℂ) :=
  ∀ᶠ i in U, Admissible (K.height i) (p i)

/-- Approximation error tends to zero, in §D units already. -/
def Still (K : LogScale B.U) (x y : ComplexBandFamily B t Unit) :=
  ∀ ⦃f h⦄, Haze K f h → Tendsto (fun i => dist (x.graph y f i) (x.graph y h i)) B.U (𝓝 0)

variable [Arena.Facts]

def curve (s : Bool) (a b : ComplexBand B t Unit) :=
  (cold s a b).graph (hot s a b)

structure Survey (s : Bool) (K : LogScale B.U) (a b c : ComplexBand B t Unit) : Prop where
  /-- In the frame, graph centers are products. -/
  first :
    curve s a b 0 = ((hot s a b).twins (cold s a b)).wire (fun _ => frame)
  second :
    curve s a c 1 = ((cold s a c).twins (hot s a c)).wire (fun _ => frame)

  /-- Center calculation. -/
  center :
    (curve s a b 0).sq (curve s a c 1) = a.sq b + a.sq c
  restricted {J} : a.Resolved b J → a.Resolved c J →
    ((curve s a b 0).onBand J).sq ((curve s a c 1).onBand J) = a.sq b + a.sq c

  /-- The good-boundary comparisons, including at the common parameter. -/
  good {f g h} : Haze K f h → Haze K g h →
    rooted ((curve s a b f).sq (curve s a c g)) = rooted (b.sq c)
  smith {f g h} : Haze K f h → Haze K g h → Safe K h → ∀ J,
    rooted (((curve s a b f).onBand J).sq ((curve s a c g).onBand J)) ≤
      rooted ((b.onBand (enlarged K J)).sq (c.onBand (enlarged K J)))

  /-- Comparison for all bounded parameters. -/
  fixed {p} : Bounded B.U p → a.graph a p = a.twins a
  bad {f g} : Bounded B.U f → Bounded B.U g →
    rooted ((curve s a b f).sq (curve s a c g)) ≤ rooted (a.sq b) + rooted (a.sq c)

def LocalEdge (s : Bool) (a b : ComplexBand B t Unit) :=
  cold s a b ≤ hot s a b ∧ (cold s a b).Local (hot s a b)

structure Findings (B : Batch α) (t : Therm) (K : LogScale B.U) : Prop where
  shows {x y : ComplexBandFamily B t Unit} {a b} : x.Shows a → y.Shows b → ∀ p,
    (x.graph y p).Shows (a.graph b p)
  pair {x y : ComplexBandFamily B t Unit} {a b} : x.Shows a → y.Shows b →
    (x.asPair y).Shows (a.twins b)
  edge {x y : ComplexBandFamily B t Unit} :
    x.Good → y.Good → (∃ C, (x.asPair y).Speed K C) → Still K x y

  numerical {a b c : ComplexBandFamily B t Unit} :
    a.Good → b.Good → c.Good → JointLocality K a b c → ∀ s,
      Still K (cold s a b) (hot s a b) ∧ Still K (cold s a c) (hot s a c) ∧
      (LocalEdge s a.obj b.obj → LocalEdge s a.obj c.obj → Survey s K a.obj b.obj c.obj)

end

end Coincidence

/-- Signs, diamond edges and transversality. Diamond applies with the weaker energy hypothesis.
`Signs` includes the squared-distance comparison, with and without restriction,
and length retention on the enlarged band. -/
class Transverse : Prop extends Arena.Facts where
  prices [Digit] : Coincidence.Prices
  gauge [Digit] : Vec.Matches Vec.gauge
  main [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] [∀ i, (B.arena i).Spry]
    {K : LogScale B.U} (wt : B.Trace K) {P} (hP : Vec.Matches P) (t : Therm) :
    Signs P B K t ∧ Coincidence.Findings B t K

end OAI.NumberTheory.Transcendence.PeriodBounds.Grid

/-! Interfaces between transversality and the energy estimates. -/

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Grid LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

class Grid.GridTransversalityLaws : Prop extends Arena.Facts where
  prices [Digit] : Coincidence.Prices
  signs [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm} {P r}
    (across : Across P B t r) (K : LogScale B.U) :
    Signs P B K t ∧ Coincidence.Findings B t K

def Vec.OrbitRateBound : Prop :=
  ∀ [Digit] (w : ℝ), ∃ r, ∀ (A : Arena) [A.FlagInterpolation] [A.Fold] [A.Spry] (P : PairGauge) (t : Therm),
    Matches P → t.width ≤ w → HodgeGridConstruction P A t r

lemma Vec.OrbitRateBound.across (h : Vec.OrbitRateBound) [Digit] (w : ℝ) :
    ∃ r, ∀ {α : Type} (B : Batch α) [B.VanishingBatch] [∀ i, (B.arena i).Spry] {P t},
      Vec.Matches P → t.width ≤ w → Across P B t r := by
  obtain ⟨r,hr⟩ := h w
  refine ⟨r, ?_⟩
  intro α B _ _ P t hp hw i
  exact hr _ _ _ hp hw

end OAI.NumberTheory.Transcendence.PeriodBounds
