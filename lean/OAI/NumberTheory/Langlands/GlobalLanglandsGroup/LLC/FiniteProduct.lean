module

public import OAI.NumberTheory.Langlands.MerBasic

/-! Products with finite tails; for global epsilon comparison. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLC

open Filter

variable {α β : Type*} {g h : α → MerUnits} {x y : MerUnits}

def FiniteProduct (g : α → MerUnits) (x : MerUnits) : Prop :=
  ∀ᶠ s : Finset α in atTop, ∏ i ∈ s, g i = x

namespace FiniteProduct

lemma one : FiniteProduct (fun _ : α => 1) 1 :=
  Eventually.of_forall fun _ => Finset.prod_const_one

lemma mul (hg : FiniteProduct g x) (hh : FiniteProduct h y) :
    FiniteProduct (fun i => g i * h i) (x * y) := by
  filter_upwards [hg,hh] with s gs hs
  rw [Finset.prod_mul_distrib,gs,hs]

lemma div (hg : FiniteProduct g x) (hh : FiniteProduct h y) :
    FiniteProduct (fun i => g i / h i) (x / y) := by
  filter_upwards [hg,hh] with s gs hs
  rw [Finset.prod_div_distrib,gs,hs]

lemma single (hg : FiniteProduct g x) (hh : FiniteProduct h x)
    (i : α) (e : ∀ j ≠ i, g j = h j) :
    g i = h i := by
  classical
  obtain ⟨s,hs,gs,hs'⟩ := ((eventually_finset_mem_atTop i).and (Eventually.and hg hh)).exists
  have a := gs.trans hs'.symm
  have b : ∏ j ∈ s.erase i, g j = ∏ j ∈ s.erase i, h j :=
    Finset.prod_congr rfl fun j hj => e _ (Finset.mem_erase.mp hj).1
  rw [← Finset.mul_prod_erase _ _ hs,← Finset.mul_prod_erase _ h hs,b] at a
  exact mul_right_cancel a

lemma fiber (hg : FiniteProduct g x) (f : α → β)
    [∀ j, Fintype {i // f i = j}] :
    FiniteProduct (fun j => ∏ i : {i // f i = j}, g i) x := by
  classical
  obtain ⟨s,hs⟩ := eventually_atTop.mp hg
  filter_upwards [eventually_ge_atTop (s.image f)] with t ht
  let e := (Equiv.sigmaFiberEquiv f).toEmbedding
  have hx : s ≤ (t.sigma fun _ => Finset.univ).map e := by
    intro i hi
    exact Finset.mem_map.mpr ⟨⟨f i,i,rfl⟩,
      Finset.mem_sigma.mpr ⟨ht (Finset.mem_image_of_mem _ hi),Finset.mem_univ _⟩, rfl⟩
  rw [← hs _ hx,Finset.prod_map,Finset.prod_sigma]
  rfl

end FiniteProduct
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLC
