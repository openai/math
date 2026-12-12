module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Flags
public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSDefs
public import Mathlib.Analysis.Matrix.Normed

/-!
# Transverse analytic flags for interpolation

 Following *Arithmetic estimates* §§5,9; using OAI.NumberTheory.Transcendence.MumfordTate.H.VHS's
horizontality (local section criterion).

`Scene`: uniform presentation of a family of transverse analytic flags
on fixed disk about 0. No separate derivative bounds needed.

`Swatch`: chart language; like "stay in a compact subset of a
flag chart", in fixed lattice coordinates. We use no injectivity:
mere holomorphic chart family. We will derive Scene in this setting.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open Filter Matrix OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open scoped Topology Matrix.Norms.Frobenius

variable {Ω I : Type} [Fintype I] [DecidableEq I]

/-- The varying holomorphic flag admits a bounded adapted holomorphic
frame with bounded inverse on a uniform disk; horizontal. -/
def Scene (u : Ultrafilter Ω) (N : ℕ) (F : Ω → ℂ → Tape ℂ I) : Prop :=
  ∃ (d : I → ℤ) (A : Ω → ℂ → Matrix I I ℂ) (C : ℝ), InScale N d ∧
    ∀ᶠ p : Ω × ℂ in (u : Filter Ω) ×ˢ 𝓝 0,
      AnalyticAt ℂ (A p.1) p.2 ∧
      ‖A p.1 p.2‖ ≤ C ∧ ‖(A p.1 p.2)⁻¹‖ ≤ C ∧
      Shows (F p.1 p.2) d (A p.1 p.2) ∧ Horizontal (F p.1) p.2

/-- Griffiths transversality, in terms of local holomorphic sections. -/
def Slopes (G : ℂ → Tape ℂ I) (z : ℂ) : Prop :=
  ∀ p s, IsSection G z p s → ∀ v, fderiv ℂ s z v ∈ G z (p-1)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Holomorphic finite flag family germ (locally analytically framed). -/
def LocallyFramed (N : ℕ) (φ : E → Tape ℂ I) (x : E) : Prop :=
  ∃ (d : I → ℤ) (A : E → Matrix I I ℂ), InScale N d ∧
    ∀ᶠ y in 𝓝 x, AnalyticAt ℂ A y ∧ Shows (φ y) d (A y)

/-- Varying transverse holomorphic disk mapped into fixed compact
in fixed chart. Explicit parameter `φ` for the chart (its inverse,
taking coordinates to flags); allows any locally analytically
framed chart family. -/
def Swatch (u : Ultrafilter Ω) (N : ℕ) (φ : E → Tape ℂ I)
    (F : Ω → ℂ → Tape ℂ I) : Prop :=
  ∃ (K : Set E) (g : Ω → ℂ → E),
    IsCompact K ∧ (∀ x ∈ K, LocallyFramed N φ x) ∧
    ∀ᶠ p : Ω × ℂ in (u : Filter Ω) ×ˢ 𝓝 0,
      AnalyticAt ℂ (g p.1) p.2 ∧ g p.1 p.2 ∈ K ∧
      F p.1 p.2 = φ (g p.1 p.2) ∧ Slopes (F p.1) p.2

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
