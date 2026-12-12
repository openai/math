module

public import OAI.NumberTheory.Transcendence.Fields.Kaehler
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import OAI.NumberTheory.Transcendence.Basic

/-! # Horizontal comparison charts and their Kähler discrepancy forms -/

@[expose] public section
noncomputable section

open Set Filter KaehlerDifferential
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

abbrev CF := IntermediateField ℚ ℂ
abbrev Forms := Ω[ℂ⁄ℚ]
abbrev Tests := Module.Dual ℂ Forms

def algLocus {ι : Type} (K : CF) (x : ι → ℂ) : Set (ι → ℂ) :=
  {y | ∀ p : MvPolynomial ι K, MvPolynomial.aeval x p = 0 → MvPolynomial.aeval y p = 0}

/-- A local comparison matrix in affine coordinates.

`c` sends Betti to de Rham; `conn` records the entries of the
connection (`∇ = d+A`). We only evaluate on `dom`.
-/
structure Chart where
  B : Type
  R : Type
  [finB : Fintype B]
  [finR : Fintype R]
  dom : Set (B → ℂ)
  comparison : (B → ℂ) → Matrix R R ℂ
  conn : B → Matrix R R (MvPolynomial B qbar)

attribute [instance] Chart.finB Chart.finR

namespace Chart

variable (C : Chart)

def connectionMatrix (x : C.B → ℂ) (b : C.B) : Matrix C.R C.R ℂ :=
  (C.conn b).map (MvPolynomial.aeval x)

def covariantDifferential (x : C.B → ℂ) : Matrix C.R C.R Forms :=
  Matrix.of fun i j =>
    D ℚ ℂ (C.comparison x i j) + ∑ b, (C.connectionMatrix x b * C.comparison x) i j • D ℚ ℂ (x b)

/-- Absolute discrepancies, or comparison forms ω. -/
def discrepancies (x : C.B → ℂ) : Matrix C.R C.R Forms :=
  Matrix.of fun i j => ∑ k, (C.comparison x)⁻¹ i k • C.covariantDifferential x k j

def discrepancySpan (x : C.B → ℂ) : Submodule ℂ Forms :=
  Submodule.span ℂ (Set.range fun ij : C.R × C.R => C.discrepancies x ij.1 ij.2)

def outputs (x : C.B → ℂ) : Set ℂ :=
  Set.range fun ij : C.R × C.R => C.comparison x ij.1 ij.2

def discrepancyMap (x : C.B → ℂ) : Tests →ₗ[ℂ] Matrix C.R C.R ℂ where
  toFun δ := (C.discrepancies x).map δ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

structure Horizontal : Prop where
  det : ∀ x ∈ C.dom, (C.comparison x).det ≠ 0
  deriv : ∀ x ∈ C.dom, ∀ i j, ∃ g : (C.B → ℂ) →L[ℂ] ℂ,
    HasFDerivWithinAt (fun y => C.comparison y i j) g C.dom x ∧
    ∀ v, g v = - ∑ b, (C.connectionMatrix x b * C.comparison x) i j * v b
  local_dom : ∀ x ∈ C.dom, C.dom ∈ 𝓝[algLocus qbar x] x

end Chart

/-- A finite tuple of charts. -/
structure Panel where
  I : Type
  [finI : Fintype I]
  chart : I → Chart

attribute [instance] Panel.finI

namespace Panel

variable (P : Panel)

abbrev Base := (i : P.I) → (P.chart i).B → ℂ
abbrev Coords := Σ i : P.I, (P.chart i).B
abbrev Target := (i : P.I) → Matrix (P.chart i).R (P.chart i).R ℂ

def In (S : Set Chart) : Prop := ∀ i, P.chart i ∈ S

def dom : Set P.Base :=
  {x | ∀ i, x i ∈ (P.chart i).dom}

def flat (x : P.Base) (ib : P.Coords) : ℂ :=
  x ib.1 ib.2

def inputs (x : P.Base) : Set ℂ :=
  Set.range (P.flat x)

def outputs (x : P.Base) : Set ℂ :=
  ⋃ i, (P.chart i).outputs (x i)

def locus (K : CF) (x : P.Base) : Set P.Base :=
  P.flat ⁻¹' algLocus K (P.flat x)

def discrepancySpan (x : P.Base) : Submodule ℂ Forms :=
  ⨆ i, (P.chart i).discrepancySpan (x i)

def discrepancyMap (x : P.Base) : Tests →ₗ[ℂ] P.Target where
  toFun δ i := (P.chart i).discrepancyMap (x i) δ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def image (x : P.Base) : Submodule ℂ P.Target :=
  LinearMap.range (P.discrepancyMap x)

def empty : Panel where
  I := Empty
  chart i := i.elim

def unit (C : Chart) : Panel where
  I := Unit
  chart _ := C

def append (Q : Panel) : Panel where
  I := P.I ⊕ Q.I
  chart := Sum.elim P.chart Q.chart

def join (Q : Panel) (x : P.Base) (y : Q.Base) : (P.append Q).Base :=
  Sum.rec x y

end Panel

/-- Discrepancy span using systems at points over K. -/
def chartDiscrepancySpan (S : Set Chart) (K : CF) : Submodule ℂ Forms :=
  ⨆ C ∈ S, ⨆ x ∈ C.dom, ⨆ _ : range x ⊆ (K : Set ℂ), C.discrepancySpan x

def IsHorizontal (S : Set Chart) : Prop :=
  ∀ C ∈ S, C.Horizontal

/-- Moving the base point on its locus (locally), discrepancy images can
only get smaller. -/
def Propagates (S : Set Chart) : Prop :=
  ∀ P : Panel, P.In S → ∀ x ∈ P.dom,
    ∀ᶠ y in 𝓝[P.locus qbar x] x, P.image y ≤ P.image x

structure Coherent (S : Set Chart) : Prop where
  horizontal : IsHorizontal S
  propagates : Propagates S
  bracket : ∀ P : Panel, P.In S → ∀ x ∈ P.dom,
    ∀ a ∈ P.image x, ∀ b ∈ P.image x, a * b - b * a ∈ P.image x
  galois : ∀ P : Panel, P.In S → ∀ x ∈ P.dom,
    ∀ a ∈ P.image x, ∀ σ : ℂ ≃+* ℂ, (fun i => (a i).map σ) ∈ P.image x

end OAI.NumberTheory.Transcendence.IteratedPeriods
