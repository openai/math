module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Tactic.IrreducibleDef

/-!
# Trace-class and Hilbert–Schmidt operators

Definitions. The extended norms are defined by testing on finite Bessel sequences
with bound 1; this makes the operator ideal estimates and lower semicontinuity
especially direct. Their usual other descriptions (orthonormal bases, singular
systems, nuclear expansions) are in later files.
The extended norms are made irreducible to bound the work of definitional
equality on the spaces `TC` and `HS`. Use `eTraceNorm_def`, `eHsNorm_def`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Schatten

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

variable (𝕜) in
/-- A family satisfying Bessel's inequality with bound one. -/
def Bessel {ι : Type*} (x : ι → E) : Prop :=
  ∀ (s : Finset ι) (z : E), ∑ i ∈ s, ‖inner 𝕜 (x i) z‖ ^ 2 ≤ ‖z‖ ^ 2

/-- Extended Hilbert–Schmidt norm. -/
irreducible_def eHsNorm (T : E →L[𝕜] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (x : Fin n → E) (_ : Bessel 𝕜 x), ‖WithLp.toLp 2 (fun i ↦ T (x i))‖ₑ

/-- Extended trace norm. -/
irreducible_def eTraceNorm (T : E →L[𝕜] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (x : Fin n → E) (_ : Bessel 𝕜 x) (y : Fin n → F) (_ : Bessel 𝕜 y),
    ∑ i, ‖inner 𝕜 (y i) (T (x i))‖ₑ

/-- A Hilbert–Schmidt operator is one with finite Hilbert–Schmidt norm. -/
def IsHS (T : E →L[𝕜] F) : Prop := eHsNorm T < ⊤

/-- A trace-class operator is one with finite trace norm. -/
def IsTraceClass (T : E →L[𝕜] F) : Prop := eTraceNorm T < ⊤

/-- Hilbert–Schmidt norm (zero if infinite). -/
def hsNorm (T : E →L[𝕜] F) : ℝ := (eHsNorm T).toReal

/-- Trace norm (zero if infinite). -/
def traceNorm (T : E →L[𝕜] F) : ℝ := (eTraceNorm T).toReal

section basis

variable (𝕜 E) [CompleteSpace E]

/-- An auxiliary index set for `basis`. -/
def index : Set E := (exists_hilbertBasis 𝕜 E).choose

/-- A choice of orthonormal basis. -/
def basis : HilbertBasis (index 𝕜 E) 𝕜 E := (exists_hilbertBasis 𝕜 E).choose_spec.choose

end basis

open Classical in
/-- Trace, defined using an orthonormal basis; zero outside trace class. -/
def trace [CompleteSpace E] (T : E →L[𝕜] E) : 𝕜 :=
  if IsTraceClass T then ∑' i, inner 𝕜 (basis 𝕜 E i) (T (basis 𝕜 E i)) else 0

variable {T : E →L[𝕜] F}

theorem IsHS.eHsNorm_lt_top (h : IsHS T) : eHsNorm T < ⊤ := h

theorem IsTraceClass.eTraceNorm_lt_top (h : IsTraceClass T) : eTraceNorm T < ⊤ := h

theorem IsHS.ofReal_hsNorm (h : IsHS T) : ENNReal.ofReal (hsNorm T) = eHsNorm T :=
  ENNReal.ofReal_toReal h.eHsNorm_lt_top.ne

theorem IsTraceClass.ofReal_traceNorm (h : IsTraceClass T) :
    ENNReal.ofReal (traceNorm T) = eTraceNorm T :=
  ENNReal.ofReal_toReal h.eTraceNorm_lt_top.ne

theorem hsNorm_nonneg (T : E →L[𝕜] F) : 0 ≤ hsNorm T := ENNReal.toReal_nonneg

theorem traceNorm_nonneg (T : E →L[𝕜] F) : 0 ≤ traceNorm T := ENNReal.toReal_nonneg

end OAI.NumberTheory.Langlands.Schatten
