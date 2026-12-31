module

public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.StarSubalgebra

/-!
# Closed algebra of steps

For the gauge computation: continuous coefficients approximable by
clopen partitions. In the compact-space applications here, approximation
is uniform and each partition may be taken finite.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

variable {X Y : Type*} [TopologicalSpace X]
  [TopologicalSpace Y]

variable (X) in
def lcAlg : StarSubalgebra ℂ C(X,ℂ) where
  carrier := {f | IsLocallyConstant f}
  add_mem' hf hg := IsLocallyConstant.add hf hg
  mul_mem' hf hg := IsLocallyConstant.mul hf hg
  algebraMap_mem' c := IsLocallyConstant.const c
  star_mem' hf := IsLocallyConstant.comp hf star

variable [CompactSpace X] [CompactSpace Y]

variable (X) in
/-- Compact-open closure of locally constant complex functions. -/
def Steps : StarSubalgebra ℂ C(X,ℂ) := (lcAlg X).topologicalClosure

namespace Steps

theorem mem_iff (f : C(X,ℂ)) :
    f ∈ Steps X ↔ f ∈ closure {x : C(X,ℂ) | IsLocallyConstant x} := Iff.rfl

theorem closed : IsClosed (Steps X : Set C(X,ℂ)) := isClosed_closure

theorem lc {f : C(X,ℂ)} (hf : IsLocallyConstant f) : f ∈ Steps X :=
  (mem_iff f).mpr (subset_closure hf)

theorem comp_mem {f : C(X,ℂ)} (hf : f ∈ Steps X) (p : C(Y,X)) :
    f.comp p ∈ Steps Y :=
  by
    apply closure_minimal _ (closed.preimage (ContinuousMap.continuous_precomp p)) hf
    intro x hx
    change x.comp p ∈ Steps Y
    apply lc
    change IsLocallyConstant (x ∘ p)
    exact IsLocallyConstant.comp_continuous hx p.continuous

/-- Pullback of steps. -/
def map (p : C(Y,X)) : Steps X →⋆ₐ[ℂ] Steps Y :=
  ((ContinuousMap.compStarAlgHom' ℂ ℂ p).comp (Steps X).subtype).codRestrict _
    fun x => comp_mem x.property p

@[simp] theorem val_map (p : C(Y,X)) (x : Steps X) :
    (map p x).val = x.val.comp p := rfl

theorem continuous_map (p : C(Y,X)) : Continuous (map p) := by
  rw [continuous_induced_rng]
  exact (ContinuousMap.continuous_precomp p).comp continuous_subtype_val

end Steps

end OAI.NumberTheory.Langlands.FundamentalCurve
