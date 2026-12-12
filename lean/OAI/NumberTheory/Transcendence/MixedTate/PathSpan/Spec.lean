module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Obs
public import OAI.NumberTheory.Transcendence.Curves.Integrals.PathMatrix

/-!
# Path-spanning theorem (interface)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.PathSpan

open NumberField Curves

/-- A punctured affine line with two ordinary endpoints. -/
structure Config (F : Type) where
  α : Type
  [finite : Finite α]
  [dec : DecidableEq α]
  p : α ↪ F
  tgt : F
  src : F
  tgt_ne (i) : tgt ≠ p i
  src_ne (i) : src ≠ p i
  ne : src ≠ tgt

attribute [instance] Config.finite Config.dec

variable {F J : Type} [Field F]

namespace Config

variable (c : Config F) (σ : F →+* ℂ)

def poles : c.α ↪ ℂ := c.p.trans ⟨_, σ.injective⟩

def source : poleDomain (c.poles σ) :=
  ⟨σ c.src, (mem_poleDomain ..).mpr fun i => σ.injective.ne (c.src_ne i)⟩

def target : poleDomain (c.poles σ) :=
  ⟨σ c.tgt, (mem_poleDomain ..).mpr fun i => σ.injective.ne (c.tgt_ne i)⟩

end Config

/-- Matrices for ordinary paths. -/
structure PathFrames (F : Type) [Field F] where
  mats (c : Config F) (L : ℕ) (σ : F →+* ℂ) : TMatrix (Word c.α L)
  isPathMatrix (c L σ) :
    IsPathMatrix (c.poles σ) (c.source σ) (c.target σ) L (mats c L σ)

namespace PathFrames
variable [NumberField F] (P : PathFrames F) (d : ObsData F J)

/-- Span of observed series for ordinary paths, restricting the column word to length 1. -/
def span : Submodule ℂ (List (Letter F J) →₀ ℂ) :=
  Submodule.span ℂ {v | ∃ c L i j, v = d.series (P.mats c L) i j ∧ j.val.length = 1}

lemma series_mem (c L i j) (h : j.val.length = 1) :
    d.series (P.mats c L) i j ∈ P.span d :=
  Submodule.subset_span ⟨_, _, _, _, rfl, h⟩

end PathFrames

def SpanningTheorem : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyComplex F],
    ∃ P : PathFrames F, ∀ (J : Type) (d : ObsData F J), d.Spans → P.span d = ⊤

end OAI.NumberTheory.Transcendence.MixedTate.PathSpan
