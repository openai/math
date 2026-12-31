module

public import OAI.NumberTheory.Langlands.FRep.PiBoxDefs
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.FRep.FRepDensity
import OAI.NumberTheory.Langlands.FRep.Continuous
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-! Simplicity and continuity of external tensor products. -/

public section

namespace OAI.NumberTheory.Langlands

open Module

section
variable {k ι : Type*} [Field k] [Finite ι] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  {W : Type*} [AddCommGroup W] [Module k W]

theorem multi_mem_of_mem_span (f : MultilinearMap k V W)
    {S : ∀ i, Set (V i)} {p : Submodule k W}
    (h : ∀ x, (∀ i, x i ∈ S i) → f x ∈ p)
    (x : ∀ i, V i) (hx : ∀ i, x i ∈ Submodule.span k (S i)) :
    f x ∈ p := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ (s : Finset ι) x, (∀ i ∈ s, x i ∈ Submodule.span k (S i)) →
      (∀ i ∉ s, x i ∈ S i) → f x ∈ p from this Finset.univ x (fun i _ ↦ hx i) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s hi ih =>
    intro y h1 h2
    let q := p.comap (f.toLinearMap y i)
    have le : Submodule.span k (S i) ≤ q := by
      rw [Submodule.span_le]
      intro v hv
      change f (Function.update y i v) ∈ p
      apply ih
      · intro j hj
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
        exact h1 j (Finset.mem_insert_of_mem hj)
      · intro j hj
        obtain rfl|hji := eq_or_ne j i
        · simpa using hv
        · rw [Function.update_of_ne hji]
          exact h2 j (by simp [hji, hj])
    have : f (Function.update y i (y i)) ∈ p := le (h1 i (Finset.mem_insert_self ..))
    simpa using this

end

namespace FRep

variable {k ι : Type} [Field k] {G : ι → Type*} [∀ i, Group (G i)]
  (X : ∀ i, FRep k (G i))

theorem dim_piBox [Fintype ι] : (piBox X).dim = ∏ i, (X i).dim := by
  classical
  refine (finrank_eq_card_basis (Basis.piTensorProduct fun i ↦ finBasis k (X i))).trans ?_
  simp [Fintype.card_pi, dim]

variable [Finite ι]

theorem map_mem_span_piBox (S : ∀ i, Set (G i)) (f : ∀ i, End k (X i))
    (hf : ∀ i, f i ∈ Submodule.span k ((X i).ρ '' S i)) :
    PiTensorProduct.map f ∈ Submodule.span k ((piBox X).ρ '' {g | ∀ i, g i ∈ S i}) := by
  refine multi_mem_of_mem_span (PiTensorProduct.mapMultilinear k _ _) ?_ f hf
  intro r hr
  apply Submodule.subset_span
  choose g hg eq using hr
  refine ⟨g,hg,?_⟩
  rw [ρ_piBox, funext eq]
  rfl

theorem span_piBox (S : ∀ i, Set (G i))
    (h : ∀ i, Submodule.span k ((X i).ρ '' S i) = ⊤) :
    Submodule.span k ((piBox X).ρ '' {g | ∀ i, g i ∈ S i}) = ⊤ := by
  classical
  let := Fintype.ofFinite ι
  let b i := finBasis k (X i)
  let B := Basis.piTensorProduct b
  let unit (s t : ∀ i, Fin (finrank k (X i))) := PiTensorProduct.map
    (fun i ↦ ((b i).coord (t i)).smulRight ((b i) (s i)))
  have apply s t u : unit s t (B u) = if u = t then B s else 0 := by
    unfold B unit
    rw [Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
    split
    · subst t
      simp [Basis.piTensorProduct_apply]
    · rename_i hne
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
      exact MultilinearMap.map_coord_zero _ i (by simp [hi])
  rw [← top_le_iff]
  intro f _
  change End k (PiTensorProduct k fun i ↦ X i) at f
  have eq : f = ∑ s, ∑ t, B.coord s (f (B t)) • unit s t := by
    refine B.ext fun u ↦ ?_
    simp [LinearMap.sum_apply, apply, smul_ite]
  rw [eq]
  exact Submodule.sum_mem _ fun s _ ↦ Submodule.sum_mem _ fun t _ ↦
    Submodule.smul_mem _ _ (map_mem_span_piBox _ _ _ (fun i ↦ by rw [h]; trivial))

variable {X}

theorem simple_piBox [IsAlgClosed k] (h : ∀ i, (X i).Simple) : (piBox X).Simple := by
  apply simple_of_span_range
  · let := Fintype.ofFinite ι
    rw [dim_piBox]
    exact Finset.prod_pos fun i _ ↦ (h i).dim_pos
  · simpa using span_piBox X (fun _ ↦ Set.univ)
      (fun i ↦ by rw [Set.image_univ]; exact (h i).span_range)

theorem isContinuous_piBox [TopologicalSpace k] [IsTopologicalRing k]
    [∀ i, TopologicalSpace (G i)] (h : ∀ i, (X i).IsContinuous) :
    (piBox X).IsContinuous := by
  let := Fintype.ofFinite ι
  let b i := finBasis k (X i)
  refine (isContinuous_iff_matrix_coeff (Basis.piTensorProduct b)).mpr fun p q ↦ ?_
  change Continuous (fun g : ∀ i, G i ↦ (Basis.piTensorProduct b).repr
    (PiTensorProduct.map (fun i ↦ (X i).ρ (g i)) (Basis.piTensorProduct b q)) p)
  simp only [Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
    Basis.piTensorProduct_repr_tprod_apply]
  exact continuous_finsetProd _ fun i _ ↦
    ((isContinuous_iff_matrix_coeff (b i)).mp (h i) _ _).comp (continuous_apply i)

end FRep
end OAI.NumberTheory.Langlands
