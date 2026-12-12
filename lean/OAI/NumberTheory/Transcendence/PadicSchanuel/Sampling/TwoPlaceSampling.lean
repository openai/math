module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.FiniteRowEstimates
public import OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.LocalCoupling
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Volume

/-!
# Matched archimedean and p-adic samples

At fixed charges and corresponding phase radii, record expected bounds
at both places and pointwise bounds for specialization. A common
target volume relates the two systems of estimates.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open Tensor.Flat PeriodRelations OAI.NumberTheory.Transcendence.Schanuel ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue Presentation Places PlaceComparison Classical

variable {p : ℕ} [Fact p.Prime] [HasFullValueGroup] {u : LocalPriceExtension p} {μ : ProductFormula.Law p} {v : Profile}
  {t T : ℝ} {J X : Type}

abbrev expectationSpace {a : Law} (b : JointMean a v t) : ExpectationSpace (Sample v t) where
  loc x := .arch x.σ
  mean := b.arch
  logBounded_one := SampleLogBounded.const _
  const_mean := b.const
  nonneg := b.nonneg

abbrev padicExpectationSpace (b : PadicJointMean μ u v T) : ExpectationSpace (PadicSample u v T) where
  loc x := ProductFormula.padicPlace x.σ
  mean := b.paid
  logBounded_one := PadicSampleLogBounded.const _
  const_mean := b.const
  nonneg := b.nonneg

structure ComplexPhase (w : J → ℝ) where
  val : J → ℂˣ
  radius (k) : ‖(val k : ℂ)‖ = Real.exp (w k)

structure PadicPhase (u : LocalPriceExtension p) (w : J → ℝ) where
  val : J → ℂˣ
  radius (k) : ν (val k : ℂ) = Real.exp (w k)
  realize (k) : (∃ z : ℂ_[p], ‖z‖ = Real.exp (w k)) → (val k : ℂ) ∈ Set.range u.ι

instance (w : J → ℝ) : Nonempty (ComplexPhase w) :=
  ⟨fun k => Units.mk0 (Real.exp (w k)) (by exact_mod_cast Real.exp_ne_zero (w k)),
   fun k => by simp⟩

instance (w : J → ℝ) : Nonempty (PadicPhase u w) := by
  have : ∀ k, ∃ z : ℂ, ν z = Real.exp (w k) ∧
      ((∃ x : ℂ_[p], ‖x‖ = Real.exp (w k)) → z ∈ Set.range u.ι) := by
    intro k
    by_cases h : ∃ x : ℂ_[p], ‖x‖ = Real.exp (w k)
    · obtain ⟨x, hx⟩ := h
      exact ⟨u.ι x, (u.norm _).trans hx, fun _ => ⟨_, rfl⟩⟩
    · obtain ⟨z, hz⟩ := HasFullValueGroup.surj (w k)
      exact ⟨z, hz, fun g => (h g).elim⟩
  choose z hz hre using this
  have hn (k) : z k ≠ 0 := by
    intro e
    simpa [e] using (hz k).symm
  exact ⟨fun k => Units.mk0 (z k) (hn k), hz, hre⟩

variable [Fintype J] [Fintype X]

def reading (r : Row J X) (x : Sample v t) (z : J → ℂˣ) : ℝ :=
  (r.eval x.σ.toAlgHom.toRingHom z).total ⟨_,x.P,.east⟩

def readingₚ (r : Row J X) (x : PadicSample u v T) (z : J → ℂˣ) : ℝ :=
  let g := r.eval x.π z
  Fintype.card X * ⨅ h : ℝ,
    (Real.log (if _ : Nonempty X then
      x.P.ρ (g.portLayout.scene (Side.east.hub h) X) (vec g.mat)
    else 0) - h * Real.log (Fintype.card X))

structure TwoPlaceBounds (b : JointMean μ.toLaw v t) (bp : PadicJointMean μ u v T)
    (w wp : J → ℝ) (g : ℝ) where
  target {X : Type} [Fintype X] (r : Row J X) : ℝ
  arch : ExpectedBounds (expectationSpace b) (ComplexPhase w)
  paid : ExpectedBounds (padicExpectationSpace bp) (PadicPhase u wp)
  arch_failureBound {X : Type} [Fintype X] {r : Row J X} {d e c}
    (hr : r.Valid μ.toLaw d e c) {ε : ℝ} (hε : 0 < ε) :
    arch.HasFailureBound (fun x z => |reading r x z.val - target r| ≤ ε*d) (loss t g d e c / ε)
  padic_failureBound {X : Type} [Fintype X] {r : Row J X} {d e c}
    (hr : r.Valid μ.toLaw d e c) {ε : ℝ} (hε : 0 < ε) :
    paid.HasFailureBound (fun x z => |readingₚ r x z.val - target r| ≤ ε*d) (loss T g d e c / ε)
  upperₚ {X : Type} [Fintype X] (r : Row J X)
    (x : PadicSample u v T) (z : J → ℂˣ) (hz : ∀ k, ν (z k : ℂ) = Real.exp (wp k))
    {a : ℝ} (ha : 0 ≤ a) (hp : Laurent.Pays (ProductFormula.padicPlace x.σ) a r.mat) :
    readingₚ r x z ≤ target r + (T*a) * Fintype.card X

def HasTwoPlaceBounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [HasFullValueGroup] (u : LocalPriceExtension p) (v : Profile) (μ : ProductFormula.Law p),
    v.Tight → Score.Conic v → PlaceComparison.HasLocalCouplings u v μ →
    ∀ (J : Type) [Fintype J] (t T : ℝ)
      (b : JointMean μ.toLaw v t) (bp : PadicJointMean μ u v T)
      (w wp : J → ℝ) (g : ℝ),
      (∀ k, t * w k = T * wp k) → 0 < g → Nonempty (TwoPlaceBounds b bp w wp g)

end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling
