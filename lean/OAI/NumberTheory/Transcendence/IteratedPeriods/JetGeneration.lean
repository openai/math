module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.TensorVariation
public import OAI.NumberTheory.Transcendence.IteratedPeriods.DetectorSeeds
public import OAI.NumberTheory.Transcendence.IteratedPeriods.MovingFrameTransversality
public import OAI.NumberTheory.Transcendence.IteratedPeriods.JetFrames
public import OAI.NumberTheory.Transcendence.Shared.Matrix.BlockDiagonal

/-!
# Diagrams generating jet-adapted frames

A diagram obtains a frame on the prescribed jet through a quotient of a
direct sum of tensor variations, specialization, and finally a restriction.
The diagram records the arithmetic and Hodge action on the comparison maps.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix Groups Filter Schanuel.Specialization OAI.Analysis.Nash
open scoped Matrix.Norms.Elementwise Topology

variable {ι : Type} [Fintype ι]

/-- Tensor block on its auxiliary arc, with moving analytic frame
realizing the filtration jointly (also varying transverse parameters).
The chart is required to be transverse in the
Griffiths sense. -/
structure TensorFiltrationExperiment (x : ι → ℂ) (I : Type) [DecidableEq I] [Fintype I] where
  b : TensorVariation x I
  warm : b.HasPolarizedLifts
  chart : FilteredFrameFamily ((ι → ℂ) × ℂ) I
  realizes : ∀ᶠ z in 𝓝 (x,(0:ℂ)), FrameRealizesFiltration (chart.frame z) (hodgeF (b.hodgeAction z.1 z.2))
  motion : chart.Transverse (x,0)

namespace TensorFiltrationExperiment

variable {x : ι → ℂ} {I D : Type} [DecidableEq I] [Fintype I] [DecidableEq D] [Fintype D]

def arc (E : TensorFiltrationExperiment x I) : Arc I := E.chart.curve (x,·)

lemma transverse (E : TensorFiltrationExperiment x I) : E.arc.Transverse :=
  E.motion.curve (by fun_prop)

variable (ex : D → TensorFiltrationExperiment x I)

def directSumArc : Arc (I × D) where
  degree j := (ex j.2).arc.degree j.1
  basis z := glBlockDiagonal (fun d => (ex d).arc.basis z)

end TensorFiltrationExperiment

variable {n : Type} [DecidableEq n] [Fintype n]

local notation "iC" => Int.castRingHom ℂ
local notation "iZ" => Int.castRingHom ℤ_[2]

/-- Stack of experiments → A ← X(q). Quotient, specialize, restrict.
F is the resulting frame on X. -/
structure JetGenerationDiagram (x : ι → ℂ) (hod : HT → GL n ℂ)
    (et : (ι → ℂ) → GalC → GL n ℤ_[2]) where
  q : ℕ
  I : Type
  D : Type
  [di : DecidableEq I]
  [fi : Fintype I]
  [dd : DecidableEq D]
  [fd : Fintype D]
  [nd : Nonempty D]
  ex : D → TensorFiltrationExperiment x I
  stack_tr : (TensorFiltrationExperiment.directSumArc ex).Transverse
  A : Type
  [da : DecidableEq A]
  [fa : Fintype A]
  Z : Arc A
  z_tr : Z.Transverse
  wt : A → ℕ
  h : HT → GL A ℂ
  adapted : IsWeightAdapted h wt
  deck : (ι → ℂ) → GalC → GL A ℤ_[2]
  F : Frame n ℂ
  π : Matrix A (I × D) ℤ
  j : Matrix A n ℤ
  surj : (TensorFiltrationExperiment.directSumArc ex).Surj Z (π.map iC)
  inj : F.Inj (Z.atPt 0) (j.map iC)
  π_hod (t) : (h t).val * π.map iC =
    π.map iC * blockDiagonal (fun d => ((ex d).b.hodgeAction x 0 t).val)
  j_hod (t) : (h t).val * j.map iC = j.map iC * (twistHodgeAction q hod t).val
  π_et (y σ) : (deck y σ).val * π.map iZ =
    π.map iZ * blockDiagonal (fun d => ((ex d).b.etaleAction y σ).val)
  j_et : ∃ s ∈ 𝓝 x, ∀ y ∈ s, ∀ σ : GalC, σ ∘ y ∈ s →
    (∀ d, ∀ f ∈ (ex d).b.auxiliaryFunctions, σ (f y) = f (σ ∘ y)) →
    (deck y σ).val * j.map iZ = j.map iZ * (twistEtaleAction q (et y) σ).val

attribute [instance] JetGenerationDiagram.di JetGenerationDiagram.fi JetGenerationDiagram.dd JetGenerationDiagram.fd JetGenerationDiagram.nd JetGenerationDiagram.da JetGenerationDiagram.fa

class JetGeneration : Prop where
  generate {ι n : Type} [DecidableEq ι] [Fintype ι] [DecidableEq n] [Fintype n]
    {x : ι → ℂ} {U : Set (ι → ℂ)} {P : ComparisonFamily U n} {et} {m : ℕ}
    {v : (ι → ℂ) → n → ℂ} {J} :
    AlgebraicIndependent ℚ x → HasDetectorSeeds x P et →
    NashAt x (fun y => v y ᵥ* (P.comparisonMatrix y)⁻¹) → ContainsJet x m v J →
    ∀ N, ∃ d : JetGenerationDiagram x (P.hodgeAction x) et, N ≤ d.q ∧ JetAdaptedFrame m (v x) J d.F

end OAI.NumberTheory.Transcendence.IteratedPeriods
