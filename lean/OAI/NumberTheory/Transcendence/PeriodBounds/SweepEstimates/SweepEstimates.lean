module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Clamping
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.Speed

/-!
# Sweeping ruler (statements)

*Arithmetic estimates* §G4 intro paragraph and its realization in the proof of G.4.
Also relevant to *p-adic Schanuel* L11460–61.
(Relevant to the preview of a specific test node with an approximately
affine temperature profile; the actual length conservation theorem
is addressed independently.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.MeshScale

open Vec Filter MeasureTheory
open scoped ENNReal Topology

abbrev TwoWire := Unit × Bool
abbrev Trace := ℤ → ℝ

section

variable [Digit] {A : Arena}

abbrev strip (J : Region) := J.all TwoWire

def line (j : ℤ) : ℝ := j * Real.log Digit.val

/-- A family of states on digit bands, obtained by splicing single-digit
states with prescribed central temperatures. -/
structure Chart (p : (J : Region) → Trace → A (Labels (strip J))) : Prop where
  central (J : Region) (f : Trace) (s : ℝ)
      (h : ∀ j ∈ Set.Ico J.lo J.hi, f j = s) :
    p J f = A.anchor _ s
  splice {J K L : Region} (h : (strip J).Parts (strip K) (strip L)) (f : Trace) :
    p J f = h.splice (p K f) (p L f)

def switch (t : Therm) (s : ℝ) : Trace :=
  fun j => if s ≤ line j then t.u else t.l

def squareSum (t : Therm) (f : Trace) : Prop :=
  Summable (fun j => (f j - switch t 0 j) ^ 2)

structure StripMap (A : Arena) (t : Therm) where
  finite : (J : Region) → Trace → A (Labels (strip J))
  paint : Trace → AmbientSpace A t TwoWire

/-- Hilbert flat in the ambient pad, in prescribed coordinates. -/
structure Palette {t : Therm} (p : StripMap A t) : Prop where
  chart : Chart p.finite
  switch (s : ℝ) : squareSum t (MeshScale.switch t s)
  lives {f : Trace} (hf : squareSum t f) : p.paint f ∈ AmbientSpace.ambient A t TwoWire
  coords {f : Trace} (hf : squareSum t f) (J : Region) :
    (p.paint f).restrict (strip J) = p.finite J f
  convergent {f g : Trace} (hf : squareSum t f) (hg : squareSum t g) :
    Summable (fun j => (f j - g j) ^ 2)
  metric {f g : Trace} (hf : squareSum t f) (hg : squareSum t g) :
    dist (p.paint f) (p.paint g) ^ 2 =
      (2 * Real.log Digit.val) * ∑' j, (f j - g j) ^ 2
  readout {f g : Trace} (hf : squareSum t f) (hg : squareSum t g) (J : Region)
      (x y : A (Labels (strip J)))
      (c : ℝ) (h : ∀ j ∈ Set.Ico J.lo J.hi, g j = f j + c) :
    OAI.NumberTheory.Transcendence.Schanuel.CAT.cross (p.paint f) (p.paint g)
        (AmbientSpace.embed t y) (AmbientSpace.embed t x) =
      c * (A.length x - A.length y)

end

/-! `R` stands for the parameter printed $A$; Lean's `A` is an arena. -/

def alloy (R : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (2 * R + 2))⁻¹ •
    (volume.restrict (Set.Icc (-R) R) + Measure.dirac (-R) + Measure.dirac R)

section

variable [Digit] {A : Arena} {t : Therm}

abbrev X (A : Arena) (t : Therm) := ComplexState A t Unit

def centerPin [A.Fold] (R k : ℝ) (f : X A t) : Prop :=
  ∀ y : X A t,
    ∫ v, dist ((lantern A t).dial (k * v)) f ^ 2 ∂(alloy R) ≤
    ∫ v, dist ((lantern A t).dial (k * v)) y ^ 2 ∂(alloy R)

def cost (k : ℝ) (f x : X A t) : ℝ≥0∞ :=
  speed x ^ 2 + ENNReal.ofReal ((k ^ 2)⁻¹ * dist f x ^ 2)

def center [A.Fold] (R k : ℝ) : X A t :=
  Classical.epsilon (centerPin R k)

def stylus [A.Fold] (R k : ℝ) : X A t :=
  Classical.epsilon fun x => ∀ y : X A t, cost k (center R k) x ≤ cost k (center R k) y

def half (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ n

def chordRate (x : X A t) (n : ℕ) : ℝ :=
  dist (x.dial (half n)) x / half n

structure Dyadic (A : Arena) (t : Therm) : Prop where
  increasing (x : X A t) : Monotone fun n => chordRate x n ^ 2
  sup (x : X A t) : speed x ^ 2 = ⨆ n, ENNReal.ofReal (chordRate x n ^ 2)
  lipschitz (x : X A t) {C : ℝ} (h : ∀ n, chordRate x n ≤ C) (s t : ℝ) :
    dist (x.dial s) (x.dial t) ≤ C * |s - t|

def integrated (w a b : X A t) (s : ℝ) : ℝ :=
  -deriv (fun v => dist (w.dial v) a ^ 2 - dist (w.dial v) b ^ 2) s

structure Tracks (w : X A t) : Prop where
  node (s : ℝ) : (w.dial s).Maxwell
  lip (s : ℝ) : OrbitLip (pair (w.dial s) (w.dial s))
  derivatives (a b : X A t) : ∀ᵐ s : ℝ, ∃ da db : ℝ,
    HasDerivAt (fun v => dist (w.dial v) a ^ 2) da s ∧
    HasDerivAt (fun v => dist (w.dial v) b ^ 2) db s ∧
    integrated w a b s = -(da - db)
  integrable (a b : X A t) (k : ℝ) :
    IntervalIntegrable (integrated w a b) volume 0 k
  exact (a b : X A t) (k : ℝ) :
    (∫ s in (0 : ℝ)..k, integrated w a b s) =
      2 * OAI.NumberTheory.Transcendence.Schanuel.CAT.cross (w.dial 0) (w.dial k) b a

/-- Exponential-edged ramp. -/
def bar (R x : ℝ) : ℝ :=
  if x < -R then Real.exp (x + R) / (2 * R + 2)
  else if R < x then 1 - Real.exp (-x + R) / (2 * R + 2)
  else (x + R + 1) / (2 * R + 2)

def traceAt (t : Therm) (R k s : ℝ) : Trace :=
  fun j => t.l + t.width * bar R ((line j - s) / k)

def dropBy (t : Therm) (R : ℝ) : ℝ :=
  -t.width / (2 * R + 2)

variable [A.Fold]

structure Pin (R k : ℝ) (f w : X A t) : Prop where
  prob : IsProbabilityMeasure (alloy R)
  moments (y : X A t) :
    Integrable (fun v => dist ((lantern A t).dial (k * v)) y ^ 2) (alloy R)
  center_node : f.Maxwell
  unique_center (y : X A t) : centerPin R k y ↔ y = f
  node : w.Maxwell
  least (y : X A t) : cost k f w ≤ cost k f y
  unique (y : X A t) : cost k f y ≤ cost k f w → y = w

structure Calibrated (R k C : ℝ) (p : StripMap A t) (f w : X A t) : Prop where
  palette : Palette p
  pin : Pin R k f w
  tracks : Tracks w
  marker (s : ℝ) :
    dist ((lantern A t).dial s).val (p.paint (switch t s)) ≤ C
  trace (s : ℝ) : squareSum t (traceAt t R k s)
  approximate (s : ℝ) :
    dist (w.dial s).val (p.paint (traceAt t R k s)) ≤ C
  drop : dropBy t R ≠ 0
  low : speed w ^ 2 ≤ ENNReal.ofReal (C / k)
  support (s : ℝ) (y : X A t) (B : ℝ)
      {r : ℝ} (hr : 0 < r) (h : dist y (w.dial s) ≤ B * r * Real.sqrt k) :
    speed (w.dial s) ^ 2 ≤ speed y ^ 2 + ENNReal.ofReal ((C * B) * r / k)

end

variable [Digit] {I : Type} {A : I → Arena} {t : Therm}

def Held (l : Filter I) (k : I → ℝ) (x : ∀ i, X (A i) t) : Prop :=
  ∃ b, ∀ᶠ i in l, (x i).Close b (k i)

def Rounding (l : Filter I) (k : I → ℝ) (c : ℝ) (J : I → Region) : Prop :=
  ∀ᶠ i in l, |((J i).lo : ℝ) + c * k i| ≤ 1 ∧ |((J i).hi : ℝ) - c * k i| ≤ 1

def Approximates (l : Filter I) (k : I → ℝ) (J : I → Region)
    (x : ∀ i, X (A i) t) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∃ C : ℝ, ∀ᶠ i in l,
    dist (x i).val (AmbientSpace.embed t ((x i).restrict (strip (J i)))) ≤
      C * Real.exp (-d * k i)

structure Ruling (l : Filter I) (k : I → ℝ) (R : ℝ) (J : I → Region)
    (w x y : ∀ i, X (A i) t) : Prop where
  slide : ∀ᶠ i in l, ∀ j ∈ Set.Ico (J i).lo (J i).hi,
    ∀ s ∈ Set.Icc 0 (k i),
      traceAt t R (k i) s j = traceAt t R (k i) 0 j + dropBy t R * (s / k i)
  near : ∃ C : ℝ, ∀ᶠ i in l, ∀ s ∈ Set.Icc 0 (k i),
    dist ((w i).dial s) (x i) ≤ C * Real.sqrt (k i) ∧
    dist ((w i).dial s) (y i) ≤ C * Real.sqrt (k i)
  measures :
    Tendsto (fun i =>
      (OAI.NumberTheory.Transcendence.Schanuel.CAT.cross ((w i).dial 0) ((w i).dial (k i)) (y i) (x i) -
        dropBy t R * ((x i).length - (y i).length)) / Real.log (k i))
      l (𝓝 0)
  measures_integral :
    Tendsto (fun i =>
      ((∫ s in (0 : ℝ)..(k i), integrated (w i) (x i) (y i) s) -
        2 * dropBy t R * ((x i).length - (y i).length)) / Real.log (k i))
      l (𝓝 0)

structure Rules [∀ i, (A i).Fold] (l : Filter I) (k : I → ℝ)
    (x y : ∀ i, X (A i) t) : Prop where
  available : ∃ c : ℝ, 0 ≤ c ∧ ∃ J, Rounding l k c J ∧
    Approximates l k J x ∧ Approximates l k J y ∧ ∃ R, c * Real.log Digit.val + 2 < R
  test (c : ℝ) (hc : 0 ≤ c) (J : I → Region) (hJ : Rounding l k c J)
      (hx : Approximates l k J x) (hy : Approximates l k J y)
      (R : ℝ) (hR : c * Real.log Digit.val + 2 < R) :
    2 < R ∧ Ruling l k R J (fun i => stylus R (k i)) x y

structure All (t : Therm) : Prop where
  dyadic (A : Arena) [A.FlagInterpolation] [A.Fold] : Dyadic A t
  instrument (R : ℝ) (hR : 2 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Arena) [A.FlagInterpolation] [A.Fold],
      ∃ p : StripMap A t, Palette p ∧
        ∀ k : ℝ, 1 ≤ k → Calibrated R k C p (center R k) (stylus R k)
  use {I : Type} (A : I → Arena) [∀ i, (A i).FlagInterpolation] [∀ i, (A i).Fold]
      (l : Filter I) (k : I → ℝ) (hk : Tendsto k l atTop)
      (x y : ∀ i, X (A i) t) (hx : Held l k x) (hy : Held l k y)
      (hxy : Tendsto (fun i => dist (x i) (y i) / Real.log (k i)) l (𝓝 0)) :
    Rules l k x y

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.MeshScale

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

/-- Sweeping ruler, also in the quinary case. -/
def RulerClaim : Prop :=
  ∀ [Digit] (t : Therm), 0 < t.width → MeshScale.All t

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
