module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitMeasurements
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.Barycenter

/-!
# Meter laws (*Arithmetic estimates* G.1–G.3)

Convexity, diamond comparison and first variation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open Filter MeasureTheory OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped Topology ComplexConjugate ENNReal Matrix.Norms.Frobenius
open SurfaceEnergy

variable [Digit] {A : Arena} {t : Therm}

local notation "N" => ComplexState A t Unit
local notation "Y" => ComplexState A t Bool

/-- Preservation of the domain of a pair cost. -/
structure Stable (D : {s : Therm} → ComplexState A s Unit → ComplexState A s Unit → Prop) : Prop where
  rev {a b : N} (h : D a b) : D b a
  turn {a b : N} (h : D a b) : D b.conj a.conj
  slice {a b : N} (h : D a b) (s : t.Span) :
    D (a.sliceLow s) (b.sliceLow s) ∧ D (a.sliceHigh s) (b.sliceHigh s)
  shift {a b : N} (h : D a b) (s : ℝ) : D (a.shift s) (b.shift s)
  rebase {a b : N} (h : D a b) (t' : Therm) (ht : t'.width = t.width) :
    D (a.rebase t') (b.rebase t')
  dial {a b : N} (h : D a b) (s : ℝ) : D (a.dial s) (b.dial s)
  compare {a b c d : N} (h : D a b) (h' : D c d) (m : Bool) :
    D (down m a c) (down m b d) ∧ D (up m a c) (up m b d)
  convex {a b c d : N} (h : D a b) (h' : D c d) (r : unitInterval) :
    D (chord a c r) (chord b d r)

def UnitaryPairBound (a b : N) (C : ℝ) : Prop :=
  a.Maxwell ∧ b.Maxwell ∧ SUCap (pair a b) C

structure Domains : Prop where
  embedding : Topology.IsClosedEmbedding (fun p : N × N => pair p.1 p.2)
  dist_pair (a b c d : N) : dist (pair a b) (pair c d)^2 = dist a c^2 + dist b d^2
  edge : Stable (A := A) (t := t) (@Edge _ A)
  arc : Stable (A := A) (t := t) (@Arc _ A)
  closed (C : ℝ) : IsClosed {p : N × N | UnitaryPairBound p.1 p.2 C}
  hcap_chord {a b c d : N} {C : ℝ} (h : UnitaryPairBound a b C) (h' : UnitaryPairBound c d C) (r : unitInterval) :
    UnitaryPairBound (chord a c r) (chord b d r) C
  orbit_closed (C : ℝ) : IsClosed {x : Y | OrbitBound x C}
  orbit_chord {x y : Y} {C : ℝ} (hx : OrbitBound x C) (hy : OrbitBound y C) (r : unitInterval) :
    OrbitBound (chord x y r) C
  orbit_dial {a b : N} {C : ℝ} (h : OrbitBound (pair a b) C) (s : ℝ) :
    OrbitBound (pair (a.dial s) (b.dial s)) C
  su_closed (C : ℝ) : IsClosed {x : Y | SUCap x C}
  su_chord {x y : Y} {C : ℝ} (hx : SUCap x C) (hy : SUCap y C) (r : unitInterval) :
    SUCap (chord x y r) C
  su_dial {a b : N} {C : ℝ} (h : SUCap (pair a b) C) (s : ℝ) :
    SUCap (pair (a.dial s) (b.dial s)) C
  disp_closed (g : Two) (hg : g.det ≠ 0) (B : ℝ) :
    IsClosed {x : Y | dist (x.wire g) x ≤ B}
  disp_chord (g : Two) (hg : g.det ≠ 0) {B : ℝ} {x y : Y}
      (hx : dist (x.wire g) x ≤ B) (hy : dist (y.wire g) y ≤ B) (r : unitInterval) :
    dist ((chord x y r).wire g) (chord x y r) ≤ B
  pair_chord (a b c d : N) (r : unitInterval) :
    chord (pair a b) (pair c d) r = pair (chord a c r) (chord b d r)

/-- Estimates on comparing `(a,b)` with the diagonal `(a,a)`.
Besides the two forward estimates and one reverse estimate
as in G.2, we display bounds for the favorable shear speed and cost
at each of the two outputs individually. -/
structure Diamond (P : PairGauge) (a b lo hi : N) (B : ℝ) : Prop where
  lo_edge : Edge a lo
  hi_edge : Edge a hi
  lo_XY : P.X a lo + P.Y a lo ≤ 1000 * (P.H a b + B^2)
  hi_XY : P.X a hi + P.Y a hi ≤ 1000 * (P.H a b + B^2)
  reverse : P.Y lo a + P.X hi a ≤ 1000 * B^2
  lo_shear : ShearBound a lo (4 * B)
  hi_shear : ShearBound hi a (4 * B)
  lo_X : P.X a lo ≤ 1000 * B^2
  hi_Y : P.Y a hi ≤ 1000 * B^2

/-- The diamond on the other end (comparing with `(b,b)`). -/
structure DualPairBounds (P : PairGauge) (a b lo hi : N) (B : ℝ) : Prop where
  lo_edge : Edge lo b
  hi_edge : Edge hi b
  lo_XY : P.X lo b + P.Y lo b ≤ 1000 * (P.H a b + B^2)
  hi_XY : P.X hi b + P.Y hi b ≤ 1000 * (P.H a b + B^2)
  lo_shear : ShearBound b lo (4 * B)
  hi_shear : ShearBound hi b (4 * B)
  lo_Y : P.Y lo b ≤ 1000 * B^2
  hi_X : P.X hi b ≤ 1000 * B^2
  reverse : P.X b lo + P.Y b hi ≤ 1000 * B^2

def walk (a b : N) (r : ℝ) : N :=
  chord a b (Set.projIcc 0 1 zero_le_one r)

structure LawsAt (P : PairGauge) : Prop where
  convex_M {a b c d : N} (h : Edge a b) (h' : Edge c d) (r : unitInterval) (α γ : ℝ) :
    P.M (chord a c r) (chord b d r) α γ ≤
      (1 - (r : ℝ)) * P.M a b α γ + (r : ℝ) * P.M c d α γ
  convex_H {a b c d : N} (h : Arc a b) (h' : Arc c d) (r : unitInterval) :
    P.H (chord a c r) (chord b d r) ≤ (1 - (r : ℝ)) * P.H a b + (r : ℝ) * P.H c d
  turn_M {a b : N} (h : Edge a b) (α γ : ℝ) :
    P.M b.conj a.conj γ α = P.M a b α γ
  turn {a b : N} (h : Arc a b) : P.H b.conj a.conj = P.H a b
  compare {a b c d : N} (h : Arc a b) (h' : Arc c d) (m : Bool) :
    P.H (down m a c) (down m b d) + P.H (up m a c) (up m b d) ≤ P.H a b + P.H c d
  slice {a b : N} (h : Arc a b) (s : t.Span) :
    P.H (a.sliceLow s) (b.sliceLow s) + P.H (a.sliceHigh s) (b.sliceHigh s) ≤ P.H a b
  shift {a b : N} (h : Arc a b) (s : ℝ) : P.H (a.shift s) (b.shift s) = P.H a b
  dial {a b : N} (h : Arc a b) (s : ℝ) : P.H (a.dial s) (b.dial s) = P.H a b
  rebase {a b : N} (h : Arc a b) (t' : Therm) (ht : t'.width = t.width) :
    P.H (a.rebase t') (b.rebase t') = P.H a b
  H_le {a b : N} {C : ℝ} (h : UnitaryPairBound a b C) : P.H a b ≤ 8 * C^2
  lsc (C : ℝ) : LowerSemicontinuousOn (fun p : N × N => P.H p.1 p.2)
    {p | UnitaryPairBound p.1 p.2 C}

structure PairOrderEstimates (P : PairGauge) : Prop where
  diagonal {a : N} (ha : a.Maxwell) (h : speed a ≠ ⊤) (α γ : ℝ) :
    P.M a a α γ = (α + γ)^2 * (speed a).toReal^2 / 2
  shear {a b : N} (h : Edge a b) {B : ℝ} (hs : ShearBound a b B) :
    P.X a b ≤ 2 * B^2 ∧ P.Y b a ≤ 2 * B^2
  diamond {a b : N} (h : Edge a b) {B : ℝ} (hd : DilationSpeedBound a B) :
    Diamond P a b (b.normalizedLow a) (b.normalizedHigh a) B
  diamond' {a b : N} (h : Edge a b) {B : ℝ} (hd : DilationSpeedBound a B) :
    Diamond P a b (a.normalizedLow b) (a.normalizedHigh b) B
  other {a b : N} (h : Edge a b) {B : ℝ} (hd : DilationSpeedBound b B) :
    DualPairBounds P a b (a.normalizedLow b) (a.normalizedHigh b) B
  other' {a b : N} (h : Edge a b) {B : ℝ} (hd : DilationSpeedBound b B) :
    DualPairBounds P a b (b.normalizedLow a) (b.normalizedHigh a) B
  normalized_self {a : N} (ha : a.Maxwell) :
    a.normalizedLow a = a ∧ a.normalizedHigh a = a
  diagonal_xy {a : N} (h : Edge a a) : P.X a a = P.Y a a

structure FirstVariationAt (P : PairGauge) : Prop where
  walk_def (a b : N) (r : unitInterval) : walk a b r = chord a b r
  variation {a b w : N} (s : ℝ) (h : Edge a b) (h' : Edge (w.dial s) (w.dial s))
      (da db : ℝ)
      (ha : HasDerivAt (fun r => dist (w.dial r) a ^ 2) da s)
      (hb : HasDerivAt (fun r => dist (w.dial r) b ^ 2) db s) :
    HasDerivAt (fun r => dist (w.dial r) a ^ 2 - dist (w.dial r) b ^ 2) (da - db) s ∧
    HasDerivWithinAt (fun r =>
      let x := walk (w.dial s) a r
      let y := walk (w.dial s) b r
      P.X x y - P.Y x y) (-(da - db)) (Set.Ici 0) 0

/-- *Arithmetic estimates* Lemma G.1 and stability for barycenters (see also `Average`). -/
class Laws : Prop where
  domains [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm} :
    Domains (A := A) (t := t)
  atA [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm} {P : PairGauge}
    (hP : Matches P) : LawsAt (A := A) (t := t) P

/-- *Arithmetic estimates* Lemma G.2, shear bound and diagonal formula. -/
class Diamonds : Prop where
  atA [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm} {P : PairGauge}
    (hP : Matches P) : PairOrderEstimates (A := A) (t := t) P

/-- *Arithmetic estimates* Lemma G.3. -/
class FirstVariation : Prop where
  atA [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm} {P : PairGauge}
    (hP : Matches P) : FirstVariationAt (A := A) (t := t) P

structure AverageAt.{u} (P : PairGauge) : Prop where
  factor {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b : Ω → N} (ha : IsL1 μ a) (hb : IsL1 μ b) :
    IsL1 μ (fun w => pair (a w) (b w)) ∧
      bary μ (fun w => pair (a w) (b w)) = pair (bary μ a) (bary μ b)
  components {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b : Ω → N} (h : IsL1 μ (fun w => pair (a w) (b w))) :
    IsL1 μ a ∧ IsL1 μ b
  disp {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b : Ω → N} (ha : IsL1 μ a) (hb : IsL1 μ b)
    {g : Two} (hg : g.det ≠ 0) {C : ℝ}
    (h : ∀ᵐ w ∂μ, dist ((pair (a w) (b w)).wire g) (pair (a w) (b w)) ≤ C) :
    let x := pair (bary μ a) (bary μ b)
    dist (x.wire g) x ≤ C
  orbit {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b : Ω → N} (ha : IsL1 μ a) (hb : IsL1 μ b)
    {C : ℝ} (h : ∀ᵐ w ∂μ, OrbitBound (pair (a w) (b w)) C) :
    OrbitBound (pair (bary μ a) (bary μ b)) C
  jensen {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b : Ω → N} (ha : IsL1 μ a) (hb : IsL1 μ b)
    {C : ℝ} (h : ∀ᵐ w ∂μ, UnitaryPairBound (a w) (b w) C) :
    UnitaryPairBound (bary μ a) (bary μ b) C ∧
      Integrable (fun w => P.H (a w) (b w)) μ ∧
      P.H (bary μ a) (bary μ b) ≤ ∫ w, P.H (a w) (b w) ∂μ

class Average.{u} : Prop where
  atA [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm} {P : PairGauge}
    (hP : Matches P) : AverageAt.{u} (A := A) (t := t) P

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
