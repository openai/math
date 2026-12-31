module

public import OAI.NumberTheory.Langlands.HilbTensor.TensorBasic

/-!
# Total families of pure tensors

We give the induction for arbitrary index types, allowing changes in finitely many slots;
also intended for later application to restricted tensor products.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

lemma multilinear_mem_of_total {R V ι : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] [TopologicalSpace V] {E : ι → Type*} [∀ i, AddCommMonoid (E i)]
    [∀ i, Module R (E i)] [∀ i, TopologicalSpace (E i)] [DecidableEq ι]
    (m : (∀ i, E i) → V)
    (hm : ∀ x i, ∃ L : E i →L[R] V, ∀ y, L y = m (Function.update x i y))
    (W : Submodule R V) (hW : IsClosed (W : Set V))
    (s : ∀ i, Set (E i)) (hs : ∀ i, Dense (Submodule.span R (s i) : Set (E i)))
    (h : ∀ x, (∀ i, x i ∈ s i) → m x ∈ W)
    (t : Finset ι) (x) (hx : ∀ i ∉ t, x i ∈ s i) : m x ∈ W := by
  induction t using Finset.induction_on generalizing x with
  | empty => exact h x fun i => hx i (Finset.notMem_empty _)
  | @insert i t _ ih =>
    obtain ⟨L, hL⟩ := hm x i
    have hspan : Submodule.span R (s i) ≤ W.comap L.toLinearMap := by
      refine Submodule.span_le.mpr fun y hy => ?_
      change L y ∈ W
      rw [hL]
      refine ih _ (fun j hj => ?_)
      by_cases hji : j = i
      · subst j
        rwa [Function.update_self]
      · rw [Function.update_of_ne hji]
        exact hx j (by simp [hji, hj])
    have : L (x i) ∈ W :=
      closure_minimal (show _ ⊆ L ⁻¹' (W : Set V) from hspan)
        (hW.preimage L.continuous) (hs i (x i))
    rwa [hL, Function.update_eq_self] at this

namespace HilbTensor

variable {ι : Type} [Finite ι] {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)]

lemma dense_of_pure_subset {W : Submodule ℂ (HilbTensor E)}
    (s : ∀ i, Set (E i)) (hs : ∀ i, Dense (Submodule.span ℂ (s i) : Set (E i)))
    (h : ∀ x, (∀ i, x i ∈ s i) → pure E x ∈ W) :
    Dense (W : Set (HilbTensor E)) := by
  classical
  let := Fintype.ofFinite ι
  have hspan : Submodule.span ℂ (Set.range (pure E)) ≤ W.topologicalClosure := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact multilinear_mem_of_total (pure E)
      (fun y i => ⟨(pure E).toContinuousLinearMap y i, fun _ => rfl⟩)
      W.topologicalClosure W.isClosed_topologicalClosure s hs
      (fun y hy => W.le_topologicalClosure (h y hy)) Finset.univ x (by simp)
  exact fun x => closure_minimal (SetLike.coe_subset_coe.mpr hspan)
    W.isClosed_topologicalClosure (dense_pure E x)

lemma dense_pure_of_total {α : ι → Type*} (f : ∀ i, α i → E i)
    (hf : ∀ i, Dense (Submodule.span ℂ (Set.range (f i)) : Set (E i))) :
    Dense (Submodule.span ℂ (Set.range (fun x : ∀ i, α i =>
      pure E (fun i => f i (x i)))) : Set (HilbTensor E)) := by
  refine dense_of_pure_subset _ hf (fun y hy => Submodule.subset_span ?_)
  choose x hx using hy
  exact ⟨x, congrArg (pure E) (funext hx)⟩

end HilbTensor

end OAI.NumberTheory.Langlands
