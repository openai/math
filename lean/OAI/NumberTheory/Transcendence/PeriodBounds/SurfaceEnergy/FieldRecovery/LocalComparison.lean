module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.PiecewiseMinimality

/-!
# Symmetric comparison localized on a piece

For "common chart" in *Arithmetic estimates* §C.9, in addition to `ChartPairBounds` in a
conformal chart, we give the triangle-setting version (Lipschitz
read using reference distance). On an open region of any piece,
with t supported on a compact subset and zero on any rim. Integrals
over that subset read triangle by triangle.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

open MetricMesh

universe u

section
variable {S : Type} {ι : Type}

/-- The fractional parameter of (C3). -/
def swivel (θ : S → ℝ) (x : S) : I :=
  ⟨Real.sin (θ x) ^ 2, sq_nonneg _, Real.sin_sq_le_one _⟩

theorem swivel_angle (θ : S → ℝ) (x : S) :
    (swivel θ x : ℝ) = Real.sin (θ x) ^ 2 := rfl

def strip (p : ι → ℂ → S) (K : Set S) (i : ι) : Set ℂ :=
  patch ∩ p i ⁻¹' K

def stripEnergy (g : Cloth ι) (p : ι → ℂ → S) (K : Set S)
    (r : S → ℝ) : ℝ :=
  ∑' i, energy (g i) (r ∘ p i) (strip p K i)

def stripSpin (g : Cloth ι) (p : ι → ℂ → S) (K : Set S)
    (r θ : S → ℝ) : ℝ :=
  ∑' i, ∫ z in strip p K i, r (p i z) ^ 2 * 2 * dirichlet (g i) (θ ∘ p i) z

variable {X : Type u} [MetricSpace X]

def stripJ (B : Form X) (M : Mesh ι) (g : Cloth ι) (p : ι → ℂ → S) (K : Set S)
    (f : S → X) : ℝ :=
  ∑' i, (energy (g i) (f ∘ p i) (strip p K i) +
    if M.neg i then -B.total (f ∘ p i) (strip p K i) else B.total (f ∘ p i) (strip p K i))

variable [MetricSpace S] [Space X]

structure TriangleComparison (B C : Form X) (M : Mesh ι) (g : Cloth ι) (p : ι → ℂ → S)
    (U K : Set S) : Prop where
  melody :
    ChordComparison (LocallyLipschitzOn U) (LocallyLipschitzOn U) (LocallyLipschitzOn U)
      (stripJ B M g p K) (stripJ C M g p K)
      (stripEnergy g p K) (stripSpin g p K)
      ((U \ K) ∪ (U ∩ seam p M.rim))
  spin (i) {r θ : S → ℝ}
      (hr : LocallyLipschitzOn U r) (ht : LocallyLipschitzOn U θ) :
    IntegrableOn (fun z => r (p i z) ^ 2 * 2 * dirichlet (g i) (θ ∘ p i) z) (strip p K i)
  energy (i) {r : S → ℝ} (hr : LocallyLipschitzOn U r) :
    IntegrableOn (dirichlet (g i) (r ∘ p i)) (strip p K i)
  cost (i) {f : S → X} (hf : LocallyLipschitzOn U f) :
    IntegrableOn (dirichlet (g i) (f ∘ p i)) (strip p K i)
  signed_density (i) {f : S → X} (hf : LocallyLipschitzOn U f) :
    IntegrableOn (B.beta (f ∘ p i)) (strip p K i)

end

class LocalComparison : Prop where
  localize
      {S : Type} [MetricSpace S] {ι : Type} [Finite ι] {M : Mesh ι} {p : ι → ℂ → S}
      (hp : M.Presents p)
      (href : ∃ L, FaceLip L p)
      {g : Cloth ι} (hg : Cloth.Smooth g)
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {B C : Form X} (hB : B.Valid) (hC : C.Valid)
      {U K : Set S} (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U) :
    TriangleComparison B C M g p U K

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
