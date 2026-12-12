module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.WeightProfiles
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.FourPointInequality
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.InvariantSubmodules
public import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.MatrixPermutations
public import OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.LocalCoupling

/-!
# A comparison of two measurements

For the arithmetic approximation and its polylogarithmic operators, construct two
measurements in one stage that satisfy the mixed four-point inequality for every target
coordinate.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
open OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.Schanuel Filter OAI.Analysis MatrixModels Calibration OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

section

variable {p n L : ℕ} [Fact p.Prime]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Calibration.Base P} {d : PolylogEncodingShape P.h P.sel}

variable [StateSpace.Facts]

structure MeasuredPair (g : TwoStageEncoding B d) (s : MeasurementStage (P.job d.d)) where
  /-- ComplexPoints data -/
  sprite : Sprite g.preset s
  /-- Output weight offset -/
  E : ℕ
  large : E + 10 * d.R ≤ s.N
  tame (arc : Bool) : (g.profile E sprite arc).ScaledTame s.K.tall s.S s.N

  /-- Marking scale -/
  χ (i : s.f.I) : (R L (s.band i))ˣ
  /-- FinalBounds offsets for marking -/
  offset (arc : Bool) (i : s.f.I) : ThetaLimit n → R L (s.band i)
  offset_x (i j) : offset true i (.x j) = 0

  /-- Shift common ⟶ arc -/
  shift (α : (P.job d.d).P) (i : s.f.I) : ThetaLimit n → R L (s.band i)
  /-- Packet digit rule in the short band. -/
  short (α) : ∀ᶠ i in s.f.V, ∀ j, let m := s.f.n i
    ((-shift α i (.x (.inl (P.sel j)))).val : ZMod (L ^ P.m m)) =
      (P.u m : ZMod (L ^ P.m m)) * (MomentPacking.samplePoints _ _ α j : ZMod (L ^ P.m m))

namespace MeasuredPair

variable {g : TwoStageEncoding B d} {s : MeasurementStage (P.job d.d)}
variable (c : MeasuredPair g s)

abbrev profile (arc : Bool) := g.profile c.E c.sprite arc

/-- FinalBounds marking transform. -/
abbrev twist (arc : Bool) (i : s.f.I) :=
  d.shape.twist (c.χ i) (c.offset arc i)

/-- Measured scene, with markings. -/
abbrev scene (arc : Bool) : Scene s d.shape.Wire :=
  LimitState.relabel (fun i => fly (c.twist arc i)) (s.m.x (c.profile arc))

lemma qiso [HasMatrixPermutationModels] [Fact L.Prime] (arc : Bool) :
    s.batch.QuasiAdditiveEquiv (fun i => fly (c.twist arc i)) :=
  CompatibleRadixScale.quasi_fly ⟨s.weight_tendsto,_,s.width_tendsto⟩ _

lemma band [HasMatrixPermutationModels] [Fact L.Prime] (arc : Bool) :
    (c.scene arc).Band 0 1 :=
  (s.m.bandDial (c.tame arc)).relabel (c.qiso arc)

abbrev trans (α : (P.job d.d).P) (i : s.f.I) :=
  d.shape.trans (c.shift α i)

/-- Seats paired for the balance law: arc seat safe, and common
seat carried into the arc seat by receiver switch. -/
abbrev peer (α : (P.job d.d).P) : Peer s L d.shape.Wire :=
  fun a b => ∀ᶠ i in s.f.V, d.Safe (a.pull i) ∧
    (b.pull i).map (c.trans α i).val.mulVecLin = a.pull i

end MeasuredPair

/-- Realized camera with balance. -/
structure BalancedMeasurement (g : TwoStageEncoding B d) (s : MeasurementStage (P.job d.d)) extends MeasuredPair g s where
  balance (α) : Balance (toMeasuredPair.peer α) (toMeasuredPair.scene true) (toMeasuredPair.scene false)

end

open Tensor.Flat LocalWeights

/-- Realization theorem. -/
def ComparisonRealization : Prop :=
  ∀ [StateSpace.Facts] [HasFullValueGroup] {p n L : ℕ} [Fact p.Prime] [Fact L.Prime], L ≠ p →
    ∀ {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
      (P : Packet D.clock z t tc L)
      (u : LocalPriceExtension p) (v : Profile),
      v.Tight → Score.Conic v → (∀ m, PlaceComparison.HasLocalCouplings u v (P.μ m)) →
      ∀ {B : Calibration.Base P} {d : PolylogEncodingShape P.h P.sel} (g : TwoStageEncoding B d),
      ∃ s, Nonempty (BalancedMeasurement g s)

end OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
