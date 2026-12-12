module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.LaurentRows
public import OAI.NumberTheory.Transcendence.PadicSchanuel.CalibrationTolerances
public import OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.LocalCoupling
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Selection
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Volume

/-!
# Coupled archimedean and p-adic comparisons

For each selected p-adic packet, choose local embeddings, phases, and
prices. Common comparisons estimate the difference of the two normalized
volumes. One-sided comparisons allow tests and phases to depend on the
p-adic sample. The avoidance conditions control both classes of tests.

The eventual estimates are for each fixed test.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.NumberTheory.Transcendence.Schanuel.Calibration Presentation Filter ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue Classical

variable {p : ℕ} [Fact p.Prime] [HasFullValueGroup]

/-- Selected p-adic place, volume and phases. -/
structure PadicSelection (_u : LocalPriceExtension p) (j : CalibrationProblem p) (f : SelectedScales j.plan) (J : Type) where
  σ (i : f.I) (b : ℕ) : ProductFormula.PadicAlgEquiv p
  price (i : f.I) (b : ℕ) : NonarchimedeanPrice ℂ (j.T (f.n i) b)
  y (i : f.I) (b : ℕ) : J → ℂˣ

/-- Data exposed by p-adic choices, for adaptive tests. -/
abbrev Token (p : ℕ) [Fact p.Prime] (J : Type) := ProductFormula.PadicAlgEquiv p × (J → ℂˣ)

abbrev arch (j : CalibrationProblem p) (f : SelectedScales j.plan) (i : f.I) (b : ℕ) : ℂ →+* ℂ :=
  (f.σ i () b).toAlgHom.toRingHom

abbrev bell (j : CalibrationProblem p) (f : SelectedScales j.plan) (i : f.I) (b : ℕ) : VolumeData :=
  ⟨_, f.price i () b, .east⟩

namespace PadicSelection
variable {J : Type} {u : LocalPriceExtension p} {j : CalibrationProblem p} {f : SelectedScales j.plan} (l : PadicSelection u j f J)

abbrev token (i : f.I) (b : ℕ) : Token p J := ⟨l.σ i b, l.y i b⟩

abbrev place (i : f.I) (b : ℕ) : Places.Place := ProductFormula.padicPlace (l.σ i b)

abbrev π (i : f.I) (b : ℕ) : ℂ →+* ℂ := u.emb (l.σ i b)

/-- Total thermal volume on the p-adic side, presenting its definition here
to keep this interface self-contained. -/
def value (i : f.I) (b : ℕ) {X : Type} [Fintype X] (g : Gen X) : ℝ :=
  Fintype.card X * ⨅ h : ℝ,
    (Real.log (if _ : Nonempty X then
      (l.price i b).ρ (g.portLayout.scene (Side.east.hub h) X) (vec g.mat)
    else 0) - h * Real.log (Fintype.card X))

variable [Fintype J]

/-- Coupling agreement at archimedean log-radii `w` and phases `z`. -/
structure AgreesWith (w : ℕ → ℕ → J → ℝ) (z : f.I → ℕ → J → ℂˣ) : Prop where
  radius (i b k) : ν (l.y i b k : ℂ) = Real.exp (w (f.n i) b k / j.plan.h (f.n i))
  realize (i b k) :
    (∃ x : ℂ_[p], ‖x‖ = Real.exp (w (f.n i) b k / j.plan.h (f.n i))) →
    (l.y i b k : ℂ) ∈ Set.range u.ι
  ease (r : ℕ → ℕ → Set (ProductFormula.PadicAlgEquiv p)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      (j.μ (f.n i)).mass (r (f.n i) b) ≤ ε * j.massFloor (f.n i)) →
    ∀ᶠ i in f.V, ∀ᶠ b in cloud, l.σ i b ∉ r (f.n i) b
  archEase (r : ℕ → ℕ → Token p J → Set Places.Arch) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      (j.plan.μ (f.n i)).mass (r (f.n i) b (l.token i b)) ≤ ε) →
    ∀ᶠ i in f.V, ∀ᶠ b in cloud, f.σ i () b ∉ r (f.n i) b (l.token i b)
  same (X : ℕ → ℕ → Type) [∀ n b, Fintype (X n b)]
    (r : ∀ n b, Row J (X n b)) {d : ℕ → ℕ → ℝ} (hd : j.plan.Fits d)
    (h : ∀ ε, 0 < ε → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      let n := f.n i
      (r n b).Valid (j.plan.μ n) (d n b) (ε * j.massFloor n) (j.common ε n b))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      let t := r (f.n i) b
      |l.value i b (t.eval (l.π i b) (l.y i b)) -
       (t.eval (arch j f i b) (z i b)).total (bell j f i b)| ≤ ε * d (f.n i) b
  arc (X : ℕ → ℕ → Token p J → Type) [∀ n b τ, Fintype (X n b τ)]
    (r : ∀ n b τ, Row J (X n b τ)) {d : ℕ → ℕ → ℝ} (hd : j.plan.Fits d)
    (h : ∀ ε, 0 < ε → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      let n := f.n i
      let t := r n b (l.token i b)
      t.Valid (j.plan.μ n) (d n b) (ε * j.massFloor n) (j.arc ε n b) ∧
      Laurent.Pays (l.place i b) (j.loc ε n b) t.mat)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ᶠ b in cloud, ∀ y' : J → ℂˣ,
      (∀ k, ν (y' k : ℂ) = Real.exp (w (f.n i) b k / j.plan.h (f.n i))) →
      let t := r (f.n i) b (l.token i b)
      l.value i b (t.eval (l.π i b) y') ≤
        (t.eval (arch j f i b) (z i b)).total (bell j f i b) + ε * d (f.n i) b

end PadicSelection

/-- Coupled selections with a common archimedean sample. -/
def HasCoupledSelection (u : LocalPriceExtension p) (j : CalibrationProblem p) (f : SelectedScales j.plan) (J : Type) [Fintype J] : Prop :=
  ∀ w : ℕ → ℕ → J → ℝ, ∃ z : f.I → ℕ → J → ℂˣ,
    (∀ i b k, ‖(z i b k : ℂ)‖ = Real.exp (w (f.n i) b k)) ∧
    ∀ s : j.P, ∃ l : PadicSelection u j f J,
      (∀ i b, l.σ i b ∈ j.packet (f.n i) s) ∧ l.AgreesWith w z

end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling
