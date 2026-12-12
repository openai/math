module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Metric
public import OAI.NumberTheory.Transcendence.Schanuel.Places.JointMean

/-!
# Probe agreement to width selection

The arithmetic input is a system of cold models, with exact ridge
geometry, contracting to each model formed from thermal samples.
The probes measure absolute discrepancies between model call prices,
testing pairs of signed tiles in one axial direction. Asymptotic
agreement *in mean* is amplified to a high-mass selection with full
axial agreement in the limit.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open Tensor Tensor.Flat Places ShiftedLattice Figure

variable {ι : Type} {s : Season ι} {v : Profile}

/-- Family of samples at full temperature. -/
abbrev Batch (s : Season ι) (v : Profile) : Type _ := ∀ i, Sample v (s.eps i)

/-- Live model for a batch of samples. -/
@[implicit_reducible] def Season.warm (s : Season ι) (a : Batch s v) : Model s :=
  s.live fun i => (a i).P

section
variable [Sound] [Frames] [HasCellAction]

structure Gauge (v : Profile) where
  cold {ι : Type} (s : Season ι) : Model s
  basic_cold {ι : Type} (s : Season ι) : Basic (cold s)
  ridge {ι : Type} (s : Season ι) : Ridge (cold s)
  basic_warm {ι : Type} (s : Season ι) (a : Batch s v) : Basic (s.warm a)
  contracts {ι : Type} (s : Season ι) (a : Batch s v) : DistanceContracts (cold s) (s.warm a)

  /-- Signed error in call prices, for two tiles in an axial direction. -/
  error {t : ℝ} (u : Sample v t) (side : Side) {X : Type} [Fintype X] [Nonempty X]
    (c : Config X) (x y y' r : ℝ) : ℝ

  detects {ι : Type} (s : Season ι) (a : Batch s v) {X : ThermalReg s.thermalScale} (hX : X.Warm)
    (c : ∀ i, Config (X i)) (x y y' r : ℝ) :
    let f := signed hX c x y
    let g := signed hX c x y'
    Tendsto (fun i => error (a i) (s.side i) (c i) x y y' r) s.U (𝓝 (
      call (f.pt (cold s)) (g.pt (cold s)) r -
      call (f.pt (s.warm a)) (g.pt (s.warm a)) r))

  agrees {ι : Type} (s : Season ι) {μ : ι → Law} (b : ∀ i, JointMean (μ i) v (s.eps i))
    {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i)) (x y y' r : ℝ) :
    Tendsto (fun i => (b i).arch fun u => min 1 |error u (s.side i) (c i) x y y' r|) s.U (𝓝 0)

structure Pick (v : Profile) where
  good (t : ℝ) : Set (Sample v t)
  mass {μ : Law} {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t in 𝓝[>] 0, ∀ b : JointMean μ v t, 1 - δ ≤ b.arch ((good t).indicator (fun _ => 1))
  axial {ι : Type} (s : Season ι) (a : Batch s v)
    (ha : ∀ᶠ i in (s.U : Filter ι), a i ∈ good (s.eps i)) :
    Axial (s.warm a)

end

def TestWidths : Prop :=
  ∀ [Sound] [Frames] [HasCellAction] {v : Profile}, Gauge v → Nonempty (Pick v)
