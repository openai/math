module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitMeasurements

/-!
# Local cost bounds for moving frames

Only a rank-dependent bound is needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open Filter MeasureTheory OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped Topology ComplexConjugate ENNReal Matrix.Norms.Frobenius
open SurfaceEnergy

def tag (ι : Type) [Fintype ι] : ℝ := (Fintype.card ι : ℝ)^2 + 1

variable [Digit] {A : Arena} {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "N" => ComplexState A t Unit
local notation "F" => Matrix ι ι ℂ

/-- Skew-Hermitian, mixing only slots with identical input. -/
def Quiet (f : ι → N) (K : F) : Prop :=
  star K = -K ∧ ∀ i j, K i j ≠ 0 → f i = f j

/-- Two bounds on a cost density `val` when left derivatives are `U,V`. -/
structure FrameCostBounds (P : PairGauge) (f : ι → N) (U V : F) (val : ℝ) : Prop where
  both (D K L : F) (hu : U = K + (D + star D))
      (hv : V = L + (Complex.I • D + star (Complex.I • D)))
      (hd : ∀ i, D i i = 0) (hk : Quiet f K) (hl : Quiet f L)
      (r : ℝ) (hr : ∀ i j, D i j ≠ 0 → P.H (f i) (f j) ≤ r) :
    val ≤ tag ι * (r * ‖D‖^2)
  hol (D K L : F) (hu : U = D + K) (hv : V = Complex.I • D + L)
      (hd : ∀ i, D i i = 0) (hk : ∀ i j, i ≠ j → K i j = 0) (hl : ∀ i j, i ≠ j → L i j = 0)
      (r : ℝ) (hr : ∀ i j, D i j ≠ 0 → P.X (f i) (f j) ≤ r)
      (b : ℝ) (hb : ∀ i, DilationSpeedBound (f i) b) :
    val ≤ tag ι * (r * ‖D‖^2 + b^2 * (‖K‖^2 + ‖L‖^2))

/-- Pointwise budget at left derivative, for use on the unit disk.
`L` bounds the size of lowering, and `r` the cost of used edges. -/
def Flex (P : PairGauge) (f : ι → N) (L r : ℝ) (T : ℂ →L[ℝ] F) : Prop :=
  ∃ D : F, (∀ i, D i i = 0) ∧ ‖D‖ ≤ L ∧
    (∀ i j, D i j ≠ 0 → P.H (f i) (f j) ≤ r) ∧
    ∀ v, ∃ K, Quiet f K ∧ T v = K + (v • D + star (v • D))

variable [A.FlagInterpolation] [A.Fold] [A.Spry]

def spark (i j : ι) (a : ℂ) : F :=
  Matrix.single i j a + Matrix.single j i (conj a)

/-- Properties at a family, in particular the single-entry formula used in *Arithmetic estimates* L6b. -/
structure Partials (P : PairGauge) (f : ι → N) (D : Dial F) : Prop where
  kernel {K} : Quiet f K → D.p K K = 0
  quiet {K L} (hK : Quiet f K) (hL : Quiet f L) (U V : F) :
    D.bill (K + U) (L + V) = D.bill U V
  triangle (U V X Y : F) :
    Real.sqrt (D.bill (U + X) (V + Y)) ≤ Real.sqrt (D.bill U V) + Real.sqrt (D.bill X Y)
  singleH {i j : ι} (hne : i ≠ j) (a : ℂ) :
    D.bill (spark i j a) (spark i j (a * Complex.I)) = ‖a‖ ^ 2 * P.H (f i) (f j)
  singleX {i j : ι} (hne : i ≠ j) (a : ℂ) :
    D.bill (Matrix.single i j a) (Matrix.single i j (a * Complex.I))
      = ‖a‖ ^ 2 * P.X (f i) (f j)
  quotes (U V : F) : FrameCostBounds P f U V (D.bill U V)

structure DensityAt : Prop where
  spark_phase (a : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ ζ : ℂ,
      spark false true (a * ζ) =
        let g := Matrix.diagonal (fun i : Bool => if i then 1 else u)
        ‖a‖ • (g * l 1 1 ζ * star g)
  spark_entries {i j : ι} (hne : i ≠ j) (a : ℂ) :
    let X := spark i j a
    X i i = 0 ∧ X i j = a ∧ X j i = conj a ∧ X j j = 0
  spark_sum (D : F) (ζ : ℂ) :
    ζ • D + star (ζ • D) = ∑ i, ∑ j, spark i j (D i j * ζ)
  partials {P : PairGauge} (hP : Matches P) (f : ι → N)
      (hf : ∀ i, (f i).Maxwell) (ho : OrbitLip (StateSpace.cfamily f))
      {B : Form (ComplexState A t ι)} (hB : Appraisal B)
      {D : Dial F} (hD : OrbitDensityFormula general glCoord (StateSpace.cfamily f) B D) :
    Partials P f D
  quotes {P : PairGauge} (hP : Matches P) (f : ι → N)
      (hf : ∀ i, (f i).Maxwell) (ho : OrbitLip (StateSpace.cfamily f))
      (B : Form (ComplexState A t ι)) (hB : Appraisal B)
      {s : Set ℂ} (hs : IsOpen s) {g : ℂ → F} (hg : ContDiffOn ℝ 1 g s)
      (hd : ∀ z ∈ s, (g z).det ≠ 0)
      {y : ℂ → ComplexState A t ι} (hy : ∀ z ∈ s, y z = (StateSpace.cfamily f).wire (g z)) :
    LocallyLipschitzOn s y ∧
    ∀ᵐ z ∂volume.restrict s,
      FrameCostBounds P f (left g z 1) (left g z Complex.I) (B.cost y z)
  rate {x : ComplexState A t ι} {B : ℝ} (ho : OrbitBound x B)
      {z : ℂ} {g : ℂ → F} (hg : ContDiffAt ℝ 1 g z) (hd : (g z).det ≠ 0)
      {y : ℂ → ComplexState A t ι} (hy : ∀ᶠ w in 𝓝 z, y w = x.wire (g w))
      (L : ℝ) (hL : ∀ v, ‖left g z v‖ ≤ L * ‖v‖)
      (C : ℝ) (hC : B * L < C) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (z,z), dist (y p.1) (y p.2) ≤ C * dist p.1 p.2
  disk {P : PairGauge} (hP : Matches P) (f : ι → N)
      (hf : ∀ i, (f i).Maxwell)
      {b : ℝ} (ho : OrbitBound (StateSpace.cfamily f) b)
      (B : Form (ComplexState A t ι)) (hB : Appraisal B)
      {g : ℂ → F} (hg : ContDiffOn ℝ 1 g (Metric.closedBall 0 1))
      (hd : ∀ z ∈ Metric.closedBall 0 1, (g z).det ≠ 0)
      {L r : ℝ} (hr : 0 ≤ r)
      (hl : ∀ z ∈ Metric.ball 0 1, Flex P f L r (left g z)) :
    let x := fun z => (StateSpace.cfamily f).wire (g z)
    let J := fun y => ∫ z in Metric.ball 0 1, B.cost y z
    let lip := (2 * b * L).toNNReal
    LipschitzOnWith lip x (Metric.closedBall 0 1) ∧ J x ≤ (tag ι * L^2 * Real.pi) * r ∧
      ∀ D : F, D.det ≠ 0 →
        let y := fun z => (x z).wire D
        LipschitzOnWith lip y (Metric.closedBall 0 1) ∧ J y = J x

class Density : Prop where
  atA [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm}
      {ι : Type} [Fintype ι] [DecidableEq ι] :
    DensityAt (A := A) (t := t) (ι := ι)

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
