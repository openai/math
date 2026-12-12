module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PrescribedLifts
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GeometricSheets


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open Filter

/-- Algebraic branch. For any input as in *Arithmetic estimates* Lemma 2.3;
at all sufficiently late scales. -/
def Branch : Prop :=
  ∀ (σ : Type) [Fintype σ] (ι : Type) [Fintype ι] (idx : σ → ι)
      (s : Stage) (x : ι → ℂ) (κ : ℝ) (e : ℕ → Equations idx),
    Seed s x κ e →
    ∀ (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L],
    ∃ (q err : ℕ → ℝ), s.Little q ∧ s.Faint err ∧
      ∀ᶠ n in atTop, (e n).Costs (q n) ∧
        ∃ z : Skin ℂ (e n), z.Respects L x ∧
          (Module.finrank ℚ z.E : ℝ) ≤ q n ∧
          Nonempty (ArchSheet z x (s.k n) (err n))

variable {F : Type} [NormedField F] [CharZero F] {ι σ : Type} [Fintype ι] [Fintype σ]

/-- Common conclusions (we include a center-test statement even
in the complex case). The differing field in the approximation
theorems is the notion of analytic sheet. -/
structure Flight (L : IntermediateField ℚ F) (x : ι → F) (idx : σ → ι) where
  stage : Stage
  dyadic : stage.Dyadic
  increasing : StrictMono stage.k
  κ : ℝ
  eqs : ℕ → Equations idx
  seed : Seed stage x κ eqs
  z (n : ℕ) : Skin F (eqs n)
  respects (n) : (z n).Respects L x
  q : ℕ → ℝ
  small : stage.Little q
  cost (n) : (eqs n).Costs (q n)
  degree (n) : (Module.finrank ℚ (z n).E : ℝ) ≤ q n
  δ : ℝ
  δ_mem : δ ∈ Set.Ioo (0 : ℝ) 1
  tests (n) : (z n).Tests (x ∘ idx) (stage.k n) δ
  η : ℝ
  η_mem : η ∈ Set.Ioo (0 : ℝ) 1
  ρ : ℕ → ℝ
  ρ_mem (n) : ρ n ∈ Set.Ioc (0 : ℝ) 1
  two (n) : 2 < stage.k n ^ (1 - η) * ρ n
  packets (n) : Packets (omega (x ∘ idx) (stage.k n)) (stage.k n ^ (1 - η) * ρ n) (ρ n)

structure ArchimedeanApproximation (L : IntermediateField ℚ ℂ) (x : ι → ℂ) (idx : σ → ι)
    extends Flight L x idx where
  err : ℕ → ℝ
  precision : stage.Faint err
  fine (n) : ArchSheet (z n) x (stage.k n) (err n)

structure PadicApproximation {p : ℕ} [Fact p.Prime] (L : IntermediateField ℚ ℂ_[p])
    (x : ι → ℂ_[p]) (idx : σ → ι)
    extends Flight L x idx where
  err : ℕ → ℝ
  precision : stage.Faint err
  fine (n) : FinSheet (z n) x (stage.k n) (err n)

def ApproxComplex : Prop :=
  ∀ (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
      (ι : Type) [Fintype ι] (x : ι → ℂ) (i : ι), Transcendental ℚ (x i) →
    ∃ (m : ℕ) (idx : Fin (m+1) → ι), idx 0 = i ∧ Nonempty (ArchimedeanApproximation L x idx)

def ApproxPadic : Prop :=
  ∀ (p : ℕ) [Fact p.Prime]
      (L : IntermediateField ℚ ℂ_[p]) [FiniteDimensional ℚ L]
      (ι : Type) [Fintype ι] (x : ι → ℂ_[p]),
    (∀ i, IsAlgebraic ℚ_[p] (x i)) →
    ∀ i, Transcendental ℚ (x i) →
      ∃ (m : ℕ) (idx : Fin (m+1) → ι), idx 0 = i ∧ Nonempty (PadicApproximation L x idx)

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
