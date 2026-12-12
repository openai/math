module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Distances
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Recovery

/-!
# Two-circle estimates

*Arithmetic estimates* §12.3: even at fixed scales compare after diagonal reweighting,
with explicit volume and distance bounds, including the displayed
estimate L23839 before choosing the scales for accuracy.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open scoped OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice CAT Metric Filter Topology
open SurfaceEnergy.JetCost
open scoped Kronecker

namespace CircleBounds

variable [InterpolationSystem] {ι : Type} {F : Pod ι} {c : Pitch F} {s : c.Stock}
variable {X : Safe F.C.mood} (w : Board ι)

abbrev Point (s : c.Stock) (X : Safe F.C.mood) := s.P (w.Rack F ◇ X)

/-- The sampling argument in unit coordinates (times roots of unity). -/
def ringPoint (u : ℝ) (τ : ι → Circle) (i : ι) : ℂ :=
  Real.exp (-u) * (τ i : ℂ)

/-- B_z on the window register, pinned on stages.
`q` in metric units (here b * R). -/
structure Lens (z : ι → ℂ) (q : ℝ) (g : Point w s X → Point w s X) : Prop where
  isometry : Isometry g
  tax x : vol (g x) = vol x + q/2
  copies (y : s.P X) : dist (s.copies _ y) (g (s.copies _ y)) ≤ q
  pins (t : s.Tray) (x : Hall F.C (w.Rack F ◇ X ◇ t.reg)) :
    ∃ y, g (s.bends t x) = s.bends t y ∧
      Pushes x.toCell y.toCell (fun i => localDiag (w.m i) (z i)⁻¹ ⊗ₖ 1)

def flaw (L u μ : ℝ) : ℝ :=
  min 1 (4 * L / (w.P * μ * u) + 1 / w.P)

/-- `r` minus log unit coordinate scale. `T` inner depth.
`μ` limit t m / R. -/
def Comparison (S T L R r μ : ℝ) (G : ℂ → s.P X) : Prop :=
  ∀ (τ₁ τ₂ : ι → Circle) (y₁ y₂),
    w.Captures G S τ₁ y₁ → w.Captures G T τ₂ y₂ →
    let u := S - r
    let v := T - r
    let b₁ := μ * u
    let b := μ * v
    let f := flaw w L u μ
    ∃ (B₁ B₂ : Point w s X → Point w s X),
      Lens w (ringPoint u τ₁) (b₁ * R) B₁ ∧
      Lens w (ringPoint v τ₂) (b * R) B₂ ∧
      let x₁ p := B₁ (w.I p y₁)
      let x₂ p := B₂ (w.I p y₂)
      (∑ p, (gap (x₁ p) (x₂ p) + gap (x₂ p) (x₁ p))) / w.P / R ≤ b + 8*L*f ∧
      (∑ p, (dist (x₁ p) (x₂ p) / R)^2) / w.P ≤ (4*L+b)*(b+8*L*f) ∧
      √((∑ p, (dist (w.I p y₁) (s.copies _ (G 0)) / R)^2) / w.P) ≤
        √(∫ z, (dist (sliceAt G T z) (G 0) / R)^2 ∂OAI.Analysis.Harmonic.circleMeasure) +
          2*b + √((4*L+b)*(b+8*L*f))

structure Snapshots (S T L R μ : ℝ) (G : ℂ → s.P X) : Prop where
  slices : Continuous (sliceAt G S) ∧ Continuous (sliceAt G T)
  outer τ : ∃ y, w.Captures G S τ y
  inner τ : ∃ y, w.Captures G T τ y
  comparison (r : ℝ) : 4*S/5 < r → r < S → Comparison w S T L R r μ G

end CircleBounds

def CircleBounds : Prop :=
  ∀ [InterpolationSystem] {ι : Type} {F : Pod ι} {c : Pitch F} [Mask.Full c.m]
    (_axes : HasAxes c.l.Radius) (s : c.Stock) (X : Safe F.C.mood)
    (w : Board ι)
    (k S T L R H θ : ℝ),
    0 < k → 0 < S → S ≤ T → 0 < L → 0 < R → 0 < H → 0 < θ →
    w.Fits k S R H θ F.b.U F.b.t →
    Batch.Cheap F.W.toPace w.all ∧
    ∃ μ, Tendsto (fun i => F.b.t i * w.m i / R) F.b.U (𝓝 μ) ∧
      Tendsto (fun i => F.b.t i * (w.m i - (1:ℝ)) / R) F.b.U (𝓝 μ) ∧
      θ/k ≤ μ ∧ μ ≤ 2*θ/k ∧ H/S ≤ w.P * μ ∧
      ∀ (G : ℂ → s.P X) (D : s.P X), DiskInput S L R G D →
        CircleBounds.Snapshots w S T L R μ G

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
