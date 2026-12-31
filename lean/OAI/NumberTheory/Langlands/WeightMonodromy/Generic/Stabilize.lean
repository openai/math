module

public import OAI.NumberTheory.Langlands.FRep.Res
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sieve
public import Mathlib.NumberTheory.NumberField.Basic
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import OAI.NumberTheory.Langlands.ClosureHom.OpenEmbedding
import OAI.NumberTheory.Langlands.OpenNumberField
import OAI.NumberTheory.Langlands.SplitGeneric

/-!
# Span stabilization

Reduce to stable matrix span by enlarging the base. Then rows representing
the character also have stable spans.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open LinearAlgebra.Langlands

open Submodule Function Module

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]

@[expose] public def Level (X : FRep k G) : Prop :=
  ∀ H : OpenSubgroup G, span k (X.ρ '' H) = span k (Set.range X.ρ)

public theorem stabilize {F : Type} [Field F] [NumberField F] (X : FRep k (AbsGal F)) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (f : ClosureHom F M),
      IsGalois ℚ M ∧ Level (X.galRes f) := by
  let S (H : OpenSubgroup (AbsGal F)) := span k (X.ρ '' H)
  obtain ⟨_, ⟨U,rfl⟩, hmin⟩ :=
    WellFoundedLT.exists_minimal inferInstance (Set.range S) ⟨_, ⊤, rfl⟩
  obtain ⟨L,_,i,hi,hU⟩ := ClosureHom.exists_range U
  have : NumberField L :=
    letI := i.base.toAlgebra
    haveI : Module.Finite F L := hi
    NumberField.of_module_finite F L
  obtain ⟨M,_,_,hg,⟨g⟩,-⟩ := exists_galois_enlargement L L
  let f := (ClosureHom.of g).comp i
  refine ⟨M,_,inferInstance,f,hg,fun H => le_antisymm (span_mono (Set.image_subset_range ..)) ?_⟩
  let V : OpenSubgroup (AbsGal F) :=
    { toSubgroup := H.toSubgroup.map f.galMap.toMonoidHom
      isOpen' := (f.isOpenEmbedding_galMap f.finite).isOpenMap _ H.isOpen }
  have hf (g) : f.galMap g ∈ U := by
    change _ ∈ U.toSubgroup
    rw [← hU]
    exact ⟨_, (ClosureHom.comp_galMap_apply ..).symm⟩
  change span k (Set.range (X.ρ ∘ f.galMap)) ≤ span k ((X.ρ ∘ f.galMap) '' H)
  rw [Set.image_comp]
  change _ ≤ S V
  have hv : S V ≤ S U := span_mono (Set.image_mono (by
    rintro _ ⟨g,-,rfl⟩; exact hf g))
  refine le_trans (span_mono ?_) (hmin ⟨V,rfl⟩ hv)
  rintro _ ⟨g,rfl⟩
  exact ⟨_,hf g,rfl⟩

public theorem Level.spans {X : FRep k G} (hX : Level X)
    {K : Type} [NontriviallyNormedField K] {R : Rows G K} {σ : K →+* k} {γ : k}
    (h : ∀ g, σ (R.coeff g) = γ * X.char g) :
    R.Spans := by
  have lin (v : R.ι → K) :
      ∃ l : Dual k (Module.End k X), ∀ g, σ (R.row g ⬝ᵥ v) = l (X.ρ g) := by
    have hv : v ∈ span K (Set.range R.col) := R.span_col.symm ▸ mem_top
    induction hv using span_induction with
    | mem _ hm =>
      obtain ⟨x,rfl⟩ := hm
      refine ⟨γ • ((LinearMap.trace k X).comp (LinearMap.mulRight k (X.ρ x⁻¹))),
        fun g => ?_⟩
      rw [R.dot,h,FRep.char, map_mul]
      rfl
    | zero => exact ⟨0,by simp⟩
    | add _ _ _ _ ih jh =>
      obtain ⟨l,hl⟩ := ih
      obtain ⟨m,hm⟩ := jh
      exact ⟨l + m, fun g => by rw [dotProduct_add, map_add,hl,hm]; rfl⟩
    | smul a _ _ ih =>
      obtain ⟨l,hl⟩ := ih
      exact ⟨σ a • l, fun g => by rw [dotProduct_smul, smul_eq_mul, map_mul,hl]; rfl⟩
  intro U
  rw [← R.span_row]
  refine le_antisymm (span_mono (Set.image_subset_range ..)) (span_le.mpr ?_)
  rintro _ ⟨g,rfl⟩
  by_contra hn
  obtain ⟨f,hne,hf⟩ := exists_dual_map_eq_bot_of_notMem hn inferInstance
  let v (i : R.ι) := f (Pi.basisFun K _ i)
  have dot (x : R.ι → K) : x ⬝ᵥ v = f x := by
    conv => rhs; rw [← sum_basisFun x, map_sum]
    simp only [v,dotProduct,map_smul,smul_eq_mul]
  obtain ⟨l,hl⟩ := lin v
  have le : span k (Set.range X.ρ) ≤ LinearMap.ker l := by
    rw [← hX U, span_le]
    rintro _ ⟨x,hx,rfl⟩
    change l (X.ρ x) = 0
    have he : f (R.row x) = 0 := by
      rw [← mem_bot K, ← hf]
      exact mem_map_of_mem (subset_span ⟨x,hx,rfl⟩)
    rw [← hl,dot,he,map_zero]
  apply hne
  apply σ.injective
  rw [← dot,hl,map_zero]
  exact le (subset_span ⟨g,rfl⟩)

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
