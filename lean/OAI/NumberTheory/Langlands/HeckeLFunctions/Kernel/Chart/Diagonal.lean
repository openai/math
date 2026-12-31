module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Chart
public import OAI.NumberTheory.Langlands.Schatten.TC

/-!
# The geometric diagonal: statement

Paper 3 §§9,26.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Chart

open Schatten

variable {U V W : Type}
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
variable (C : Chart U V W)

/-- Kernel action in a given degree. -/
def op (w : W) (d) : C.r.gr d →L[ℂ] C.r.gr d :=
  (C.r.p d) ∘L C.act w ∘L C.r.i d

/-- Trace-class operators, graded, with max of trace norms. -/
abbrev EndTrace :=
  ∀ d : Fin 3, TC ℂ (C.r.gr d) (C.r.gr d)

/-- Geometric diagonal identities. Unpack as follows.

* Künneth description: exterior product `C.includeK` maps the projective kernel
  space `C.K` isomorphically onto valid classes with inverse `C.coords`.
  (Right inverse tautological by `Valid`; `coords_include` gives left inverse.)
* The kernel action on classes respects grades, with each grade trace class.
  Under the exterior product it moreover identifies the kernel space
  isomorphically with graded trace-class operators.
* The geometric diagonal computes supertrace; cube computes composition.
-/
structure Diagonal : Prop where
  coords_include (t) : C.coords (C.includeK t) = t
  stable {w} (hw : C.Valid w) (d a) :
    C.act w (C.r.i d a) = C.r.i d (C.op w d a)
  equivalence : ∃ e : C.K ≃L[ℂ] C.EndTrace, ∀ t d, C.op (C.includeK t) d = (e t d).val
  diag {w} (hw : C.Valid w) : C.diag w = ∑ d : Fin 3, (-1) ^ d.val * trace (C.op w d)
  cube {w w'} (hw : C.Valid w) (hw' : C.Valid w') :
    C.Valid (C.cube w w') ∧
    ∀ d, C.op (C.cube w w') d = C.op w' d ∘L C.op w d

variable {C}

theorem Diagonal.traceClass (h : C.Diagonal) {w} (hw : C.Valid w) (d) :
    IsTraceClass (C.op w d) := by
  obtain ⟨e, he⟩ := h.equivalence
  unfold Valid at hw; rw [← hw, he]
  exact TC.isTraceClass _

theorem Diagonal.ext (h : C.Diagonal) {w w'} (hw : C.Valid w) (hw' : C.Valid w')
    (he : ∀ d, C.op w d = C.op w' d) : w = w' := by
  obtain ⟨e, he'⟩ := h.equivalence
  unfold Valid at hw hw'
  rw [← hw, ← hw']
  refine congrArg _ (e.injective (funext fun d => ?_))
  apply StrongerNorm.Space.ext
  rw [← he', ← he', hw, hw']
  exact he d

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Chart
