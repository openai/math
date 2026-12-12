module

public import OAI.NumberTheory.Transcendence.Arith.Local.Basic

/-!
# Submodules over valuation rings
-/

namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local Filter Topology

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {I : Type*} [Finite I]

/-- Any module in a finite cube over a valuation field is closed. -/
public theorem isClosed_module (M : Submodule (integers K) (I → K)) :
    IsClosed (M : Set (I → K)) := by
  classical
  obtain ⟨s,hsub,hspan,hli⟩ := exists_linearIndependent K (M : Set (I → K))
  let v (i : s) := (i.val : I → K)
  let V := Submodule.span K (Set.range v)
  have := hli.finite
  let := Fintype.ofFinite s
  let b : Module.Basis s K V := Module.Basis.span hli
  choose f hf using fun i => (b.coord i).exists_extend
  have he (x : I → K) (hx : x ∈ M) : ∑ i, f i x • v i = x := by
    have h : x ∈ V := by
      rw [show V = _ from congrArg (Submodule.span K) (Subtype.range_val (s := s)), hspan]
      exact Submodule.subset_span hx
    refine Eq.trans ?_ <| congrArg V.subtype (b.sum_repr ⟨x,h⟩)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    congr 1
    · exact LinearMap.congr_fun (hf i) ⟨x,h⟩
    · exact congrArg V.subtype (Module.Basis.span_apply hli i).symm
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have hs : ∑ i, f i x • v i = x := closure_minimal
    (fun x hx => he x hx)
    (isClosed_eq (continuous_finsetSum _ (fun i _ => (f i).continuous_on_pi.smul continuous_const))
      continuous_id') hx
  have hb : ∀ᶠ y in 𝓝 x, ∀ i, f i x - f i y ∈ integers K := by
    rw [Filter.eventually_all]
    intro i
    exact ((isOpen_integers K).preimage
      (continuous_const.sub (f i).continuous_on_pi)).mem_nhds <| by simp
  obtain ⟨y,hy,h⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually hb).exists
  have : x - y ∈ M := by
    rw [← hs, ← he y hy, ← Finset.sum_sub_distrib]
    refine sum_mem fun i _ => ?_
    rw [← sub_smul]
    exact M.smul_mem ⟨_, h i⟩ (hsub i.prop)
  exact (sub_add_cancel x y) ▸ M.add_mem this hy

public theorem isClosed_module_int (M : Submodule (integers K) (I → integers K)) :
    IsClosed (M : Set (I → integers K)) := by
  let f : (I → integers K) →ₗ[integers K] I → K :=
    { toFun := fun x i => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := fun _ _ h => funext fun i => Subtype.ext (congrFun h i)
  rw [← Submodule.comap_map_eq_of_injective hf M]
  exact (isClosed_module (M.map f)).preimage (f := f) (continuous_pi fun i =>
    continuous_subtype_val.comp (continuous_apply i))

end OAI.NumberTheory.Transcendence.Modularity
