module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Arc
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Framed
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries

/-!
# Separating Taylor coefficients

In an étale parameter neighborhood, take formal flags on polynomial arcs
through a chosen point. In horizontal (Betti) coordinates they are described
by holomorphic projector equations. Testing conditions on all rational rays
forces coefficientwise conditions on a neighborhood.

For *Arithmetic estimates* L19662–78. `SeparatesCoefficients` is the general separation statement.
`Optics` is for `Panel` on a patch (in particular, for the panels
with seeds used for detection).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open FormalFlags Matrix Filter
open scoped PowerSeries LaurentSeries _root_.Topology

/-- Taylor expansion on a disk, as a Laurent series. -/
def expandL (f : ℂ → ℂ) : ℂ⸨X⸩ :=
  ↑(taylorSeries 0 f)

/-- Loss condition for a linear endomorphism. -/
def FormalFlags.ModuleFlag.Margin {R : Type} [CommRing R] {n : Type} [Fintype n]
    (F : ModuleFlag R n) (m : ℤ) (A : Matrix n n R) : Prop :=
  ∀ i, ∀ v ∈ F i, A *ᵥ v ∈ F (i - m)

/-- Separation, general form. Displacement coordinates. -/
def SeparatesCoefficients : Prop :=
  ∀ (σ m n : Type) [Fintype σ] [Fintype m] [Fintype n]
    (B : (σ → ℂ) → Matrix m n ℂ) (v : n → ℂ⸨X⸩),
    (∀ i j, AnalyticAt ℂ (fun t => B t i j) 0) →
    (∀ b : σ → ℚ,
      (Matrix.of fun i j => expandL (fun s => B (fun k => b k * s) i j)) *ᵥ v = 0) →
    ∀ᶠ t in 𝓝 0, ∀ q, B t *ᵥ (fun j => (v j).coeff q) = 0

variable {K : IntermediateField ℚ ℂ} {D : Desk K} {σ : Type}

def Starts (a : σ → Polynomial K) : Prop := ∀ i, (a i).eval 0 = 0

def travel (a : σ → Polynomial K) (s : ℂ) : σ → ℂ :=
  fun i => (a i).eval₂ (algebraMap K ℂ) s

variable {p : ℕ} [Fact p.Prime] {H J : Hall} {f : Hom J H}
  {n : Type} [DecidableEq n] [Fintype n]

/-- The transported flag in horizontal coordinates: extend coefficients
from K to ℂ and take across by basepoint comparison. -/
def Panel.toCodex (X : Panel p J n) (y : J.Mark) (F : ModuleFlag K⸨X⸩ n) : ModuleFlag ℂ⸨X⸩ n :=
  (F.vecScale (LaurentSeries.mapHom (algebraMap K ℂ))).map
    ((X.P y).val.map (algebraMap ℂ ℂ⸨X⸩))

namespace Patch

/-- Parameter displacement. -/
def diff (B : Patch σ f) (y z : J.Mark) (i : σ) : ℂ :=
  J.eval z (B.coord i) - J.eval y (B.coord i)

/-- Linear equations pinning a flag: idempotents and the equations
for membership and for filtration loss. -/
structure Equations {R : Type} [CommRing R] (F : ModuleFlag R n) (Z : ℤ → Matrix n n R) : Prop where
  idem (j) : IsIdempotentElem (Z j)
  mem (j) (v : n → R) : v ∈ F j ↔ (1 - Z j) *ᵥ v = 0
  loss (m) (A : Matrix n n R) :
    F.Margin m A ↔ ∀ j, (1 - Z (j - m)) * A * Z j = 0

variable [Fintype σ]

/-- A holomorphic inverse chart on the fiber. -/
structure Chart (B : Patch σ f) (y : J.Mark) (z : (σ → ℂ) → J.Mark) : Prop where
  center : z 0 = y
  near_zero : ∀ᶠ t in 𝓝 0, ContinuousAt z t ∧
    z t ∈ B.fiber y ∧ B.diff y (z t) = t ∧
    ∀ r, AnalyticAt ℂ (fun u => J.eval (z u) r) t
  near_point : ∀ᶠ y' in 𝓝[B.fiber y] y, z (B.diff y y') = y'

variable (B : Patch σ f) (g : Pass D J) (X : Panel p J n)

local notation "y₀" => g.lift D.zero

/-- Picture of all the arc flags in horizontal coordinates for a fixed chart. -/
structure Portrait (z : (σ → ℂ) → J.Mark) (Z : ℤ → (σ → ℂ) → Matrix n n ℂ) : Prop where
  chart : B.Chart y₀ z
  finite : (Set.range Z).Finite
  germ : ∀ᶠ t in 𝓝 0, (∀ j l k, AnalyticAt ℂ (fun u => Z j u l k) t) ∧
    Equations (X.fiber (z t)).F (fun j => Z j t)
  formal {a F} : Starts a → B.HasArcFlag g X a F →
    Equations (X.toCodex y₀ F) (fun j => Matrix.of fun l k =>
      expandL (fun s => Z j (travel a s) l k))

/-- The Taylor separation result on a patch, for vectors and operators.
The conclusions are simultaneous for all series coefficients. -/
structure Focus : Prop where
  portrait : ∃ z Z, B.Portrait g X z Z
  vector (j : ℤ) (v : n → ℂ⸨X⸩) :
    (∀ b : σ → ℚ, ∀ F, B.HasArcFlag g X (ray b) F → v ∈ X.toCodex y₀ F j) →
    ∀ᶠ y in 𝓝[B.fiber y₀] y₀, ∀ q, (fun i => (v i).coeff q) ∈ (X.fiber y).F j
  operator (m : ℤ) (A : Matrix n n ℂ⸨X⸩) :
    (∀ b : σ → ℚ, ∀ F, B.HasArcFlag g X (ray b) F → (X.toCodex y₀ F).Margin m A) →
    ∀ᶠ y in 𝓝[B.fiber y₀] y₀, ∀ q,
      ModuleFlag.Margin (X.fiber y).F m (A.map fun a => a.coeff q)

/-- For applications, reading coefficients in de Rham coordinates;
also tracking lifts and giving a membership test. -/
structure Refocus : Prop where
  vector (j : ℤ) (v : n → K⸨X⸩) :
    (∀ b : σ → ℚ, ∀ F, B.HasArcFlag g X (ray b) F → v ∈ F j) →
    ∀ᶠ y in 𝓝[B.fiber y₀] y₀, ∀ q,
      (X.P y₀).val *ᵥ (fun i => ↑((v i).coeff q)) ∈ (X.fiber y).F j
  operator (m : ℤ) (A : Matrix n n K⸨X⸩) :
    (∀ b : σ → ℚ, ∀ F, B.HasArcFlag g X (ray b) F → F.Margin m A) →
    ∀ᶠ y in 𝓝[B.fiber y₀] y₀, ∀ q, ModuleFlag.Margin (X.fiber y).F m
      ((X.P y₀).val * (A.map fun a => (a.coeff q : ℂ)) * ((X.P y₀)⁻¹).val)
  rank {a F} : Starts a → B.HasArcFlag g X a F → ∀ j,
    Module.finrank K⸨X⸩ (F j) = Module.finrank ℂ ((X.fiber y₀).F j)
  mirror {a F} : Starts a → B.HasArcFlag g X a F →
    ∃ z : ℂ → J.Mark, z 0 = y₀ ∧ ContinuousAt z 0 ∧
      (∀ᶠ s in 𝓝 0, z s ∈ B.fiber y₀ ∧ B.diff y₀ (z s) = travel a s) ∧
      ∀ (j : ℤ) (v : n → K⟦X⟧) (u : ℂ → n → ℂ),
        (∀ i, AnalyticAt ℂ (fun s => u s i) 0) →
        (∀ i, taylorSeries 0 (fun s => u s i) =
          PowerSeries.map (algebraMap K ℂ) (v i)) →
        ((fun i => ↑(v i)) ∈ F j ↔
          ∀ᶠ s in 𝓝 0, (X.P y₀).val *ᵥ u s ∈ (X.fiber (z s)).F j)

end Patch

/-- Description by equations and Taylor separation on any patch for
a sound system, in the *Arithmetic estimates* setting. For the flags on arcs in this
statement see also the transport and arc-lifting claims. -/
class Optics : Prop where
  focus {K : IntermediateField ℚ ℂ} [IsAlgClosed K] {D : Desk K} {σ : Type} [Fintype σ]
      {H J : Hall} {f : Hom J H} {n : Type} [DecidableEq n] [Fintype n]
      (B : Patch σ f) (g : Pass D J) {X : Panel 2 J n} (h : X.Sound) :
    B.Focus g X
  refocus {K : IntermediateField ℚ ℂ} [IsAlgClosed K] {D : Desk K} {σ : Type} [Fintype σ]
      {H J : Hall} {f : Hom J H} {n : Type} [DecidableEq n] [Fintype n]
      (B : Patch σ f) (g : Pass D J) {X : Panel 2 J n} (h : X.Sound) :
    B.Refocus g X

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
