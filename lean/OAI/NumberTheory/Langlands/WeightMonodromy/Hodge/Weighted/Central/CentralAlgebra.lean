module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Central
public import OAI.NumberTheory.Langlands.FRep.Subrep

/-!
# Image algebra representation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted


namespace Central
variable {k G : Type} [Field k] [Group G] (X : FRep k G)


abbrev regular : FRep k G := FRep.of
  ((Algebra.lmul k (imageAlgebra X)).toMonoidHom.comp (action X))

theorem regular_one (g : G) : (regular X).ρ g 1 = action X g := mul_one _

theorem span_action : Submodule.span k (Set.range (action X)) = ⊤ := by
  let f := X.ρ.asAlgebraHom.rangeRestrict
  rw [eq_top_iff]
  rintro a -
  obtain ⟨x,rfl⟩ := X.ρ.asAlgebraHom.rangeRestrict_surjective a
  change f x ∈ _
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    exact Submodule.subset_span ⟨g, Subtype.ext (X.ρ.asAlgebraHom_of g).symm⟩
  | add _ _ h h' =>
    rw [map_add]
    exact Submodule.add_mem _ h h'
  | smul _ _ h =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ h

theorem cyclic :
    Submodule.span k (Set.range fun g => (regular X).ρ g 1) = ⊤ := by
  rw [show (fun g => (regular X).ρ g 1) = action X from funext (regular_one X)]
  exact span_action X

theorem detects {τ} (h : Test X τ) (a : regular X)
    (ha : ∀ g, τ ((regular X).ρ g a) = 0) : a = 0 := by
  apply h.nondegenerate
  intro b
  have hb : b ∈ Submodule.span k (Set.range (action X)) := span_action X ▸ Submodule.mem_top
  induction hb using Submodule.span_induction with
  | mem _ hb => obtain ⟨g,rfl⟩ := hb; exact ha g
  | zero => rw [zero_mul,map_zero]
  | add _ _ _ _ h k => rw [add_mul,map_add,h,k,add_zero]
  | smul _ _ _ h => rw [smul_mul_assoc,map_smul,h,smul_zero]

theorem regular_embeds : (regular X).Embeds (X.copies X.dim) := by
  let b : Module.Basis (Fin X.dim) k X := Module.finBasis k X
  let T : regular X →ₗ[k] (X.copies X.dim) := LinearMap.pi fun i =>
    LinearMap.applyₗ (b i) ∘ₗ (imageAlgebra X).val.toLinearMap
  refine ⟨⟨T, fun g => LinearMap.ext fun _ => rfl⟩, ?_⟩
  exact fun _ _ h => Subtype.ext (b.ext fun i => congrFun h i)

theorem subquotient_regular : X.IsSubquotient ((regular X).copies X.dim) := by
  let b : Module.Basis (Fin X.dim) k X := Module.finBasis k X
  let T : ((regular X).copies X.dim) →ₗ[k] X := ∑ i,
    LinearMap.applyₗ (b i) ∘ₗ (imageAlgebra X).val.toLinearMap ∘ₗ LinearMap.proj i
  apply FRep.Hom.isSubquotient ⟨T, ?_⟩
  · intro v
    refine ⟨fun i => b.repr v i • (1 : regular X), ?_⟩
    change T _ = _
    dsimp only [T]
    rw [LinearMap.sum_apply]
    exact b.sum_repr v
  · intro g
    apply LinearMap.ext
    intro a
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    dsimp only [T]
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    rfl

end Central
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
