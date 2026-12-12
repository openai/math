module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.PointwiseBound

/-!
# SelectionCriterion

*Arithmetic estimates* B10 choice rule. Treat the coordinates, switches etc via a deterministic
criterion; this pins probabilistic availability of resulting conditions
and also the concrete longest-list selection in B10.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
open ExactCosts EmbeddingLaw Arith OAI.NumberTheory.Transcendence.Schanuel Presentation
open GHZ (Tile Bin)

section
variable {ι : Type} {X : ι → Type 1} [∀ i, MeasurableSpace (X i)]
  (l : Filter ι) (μ : ∀ i, Measure (X i))

def Likely (A : ∀ i, Set (X i)) :=
  Tendsto (fun i => μ i (A i)ᶜ) l (𝓝 0)

def fitsPrefix (p : ℕ → ∀ i, Set (X i)) (i : ι) (n : ℕ) : Set (X i) :=
  {x | ∀ k < n, x ∈ p k i}

structure SelectionCriterion : Prop where
  prob (A) (h : ∀ i, NullMeasurableSet (A i) (μ i)) :
    Likely l μ A ↔ Tendsto (fun i => μ i (A i)) l (𝓝 1)
  cond (B : ∀ i, Set (X i)) (c : ℝ≥0∞) (hc : c ≠ 0) (e : ∀ i, μ i (B i) = c)
    {A} (h : Likely l μ A) :
    Likely l (fun i => (μ i)[| B i]) A
  longest (p : ℕ → ∀ i, Set (X i)) (h : ∀ k, Likely l μ (p k))
    (B : ι → ℕ) (hv : Tendsto B l atTop)
    (V : ∀ i, Set (X i)) (hae : ∀ i, ∀ᵐ x ∂(μ i), x ∈ V i) :
    ∃ (N : ι → ℕ) (x : ∀ i, X i),
      (∀ i, IsGreatest {n | n ≤ B i ∧ 0 < μ i (fitsPrefix p i n)} (N i)) ∧
      (∀ i, x i ∈ V i ∧ x i ∈ fitsPrefix p i (N i)) ∧
      Tendsto N l atTop ∧
      ∀ k, ∀ᶠ i in l, x i ∈ p k i
end

section
variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

abbrev EmbeddedPrice (K : Type) [Field K] (v : RPlace) (t : ℝ) :=
  (K →+* completedAt v) × Warm v t

def Supported {S} (D : Roof K S) {v} (hv : v ∈ S) {t} (ht : 0 < t)
    (z : EmbeddedPrice K v t) : Prop :=
  z.2 ∈ ((D.sheet _ ht).law v hv z.1).support

/-- For one column: high probability of finite tests. -/
structure PriceConcentration [OperatorBounds] {S} (D : Roof K S) {v} (hv : v ∈ S) {ι : Type}
    (b : ChargeScale ι) : Prop where
  holds (m : Mount v) (d : ι → Side) (A : ∀ i, Set (EmbeddedPrice K v (b.t i)))
    (imp : ∀ z : ∀ i, EmbeddedPrice K v (b.t i),
      (∀ i, Supported D hv (b.t_pos i) (z i)) →
      FlagTemplateLaws (m.oven b (fun i => (z i).2) d) →
      ∀ᶠ i in b.U, z i ∈ A i) :
    Likely b.U (fun i => (D.sheet _ (b.t_pos i)).joint v hv) A
end

structure PriceSelectionLaws : Prop where
  pinboard {ι : Type} {X : ι → Type 1} [∀ i, MeasurableSpace (X i)]
    (l : Filter ι) (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] :
    SelectionCriterion l μ
  bulletin [OperatorBounds] {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {S} {D : Roof K S} {v} {hv : v ∈ S}
    (e : Lease D v hv) {ι : Type} (b : ChargeScale ι) :
    PriceConcentration D hv b
  readable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] (B : ConicProfile K)
    {X : Type} [Fintype X] [Nonempty X] (p q : Tile X)
    (hp : InMat B.incl.fieldRange p.gen.mat) (hq : InMat B.incl.fieldRange q.gen.mat)
    (a : Bin p.gen.portLayout q.gen.portLayout) (d : Side) (s : ℝ) (v : RPlace)
    (m : Mount v) (t : ℝ)
    (f : EmbeddedPrice K v t → (ℂ →+* ℂ))
    (h : ∀ z, Route B (m.emb.comp z.1) (f z)) :
    Measurable (fun z => bid (voyage (f z) p) (voyage (f z) q) a s (m.wheel z.2 d))

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
