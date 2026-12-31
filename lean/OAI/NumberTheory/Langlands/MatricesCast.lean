module

public import OAI.NumberTheory.Langlands.MatricesLocalization
public import OAI.NumberTheory.Langlands.AG.Duality

/-! # Bounded generating sets for split inputs -/

@[expose] public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op

variable {C : Type 1} [Category.{1} C] [Limits.HasPullbacks C]
  [BM C] [Biv C] {X T : C}

/-- Generation as graded module in degrees [-b,0]. -/
def Generates (b : ℤ) (I : Type) [Fintype I] (f : X ⟶ T) : Prop :=
  ∃ (g : I → Op f) (d : I → ℤ), (∀ i, (g i).HasDegree (d i)) ∧
    (∀ i, d i ∈ Set.Icc (-b) 0) ∧
    ∀ (a : Op f) (n : ℤ), a.HasDegree n → ∃ c : I → A T,
      (∀ i, (c i).HasDegree (n - d i)) ∧ (∑ i, scale (c i) (g i)) = a

end OAI.NumberTheory.Langlands.AG.Op

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fix
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [Finite E] [BM (Space k)] [Biv (Space k)]

/-- Cell count input. -/
class CellCount : Prop where
  generates {A : CommAlgCat.{0} k} [PerfectRing A p] [Good (Spec A)]
    {x : CH (Spec A)} {d : ℤ} (h : Duality x d)
    {u v : List (Step n E)} {t : Spec A ⟶ torus p k n E}
    {Y : Space k} {f : Y ⟶ Spec A} {g : Y ⟶ pair p k u v}
    (s : IsPullback g f (pair.fst .. ≫ chain.src ..) (t ≫ input ..)) :
    Op.Generates (wordDim u + (wordDim v : ℤ)) (Matches u v) f

end OAI.NumberTheory.Langlands.LatticeModifications.Fix
