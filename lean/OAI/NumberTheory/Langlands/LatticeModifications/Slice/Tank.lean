module
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Glossary
public import OAI.NumberTheory.Langlands.AG.Op.RightFactor

/-! # Absolute operational push and cap -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slice

open AG Space _root_.CategoryTheory

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
  {X Y Z : Space k}

def flood (f : X ⟶ Y) : Op X.toPt →ₗ[ℚ] Op Y.toPt := Op.postₗ f rfl

lemma flood_comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hz : BRep Z.toPt) (hf : BProper f) (hg : BProper g) (θ) :
    flood g (flood f θ) = flood (f ≫ g) θ :=
  Op.post_post _ hf hg hz rfl rfl rfl

lemma flood_injective {f : X ⟶ Y} (hy : BRep Y.toPt) (hf : BEquiv f) :
    Function.Injective (flood f) :=
  (Op.post_bijective hy hf rfl).injective

def soak : Op X.toPt →ₗ[ℚ] A X →ₗ[ℚ] Op X.toPt :=
  Op.thenAsₗ (Category.id_comp _)

lemma soak_soak (hx : BRep X.toPt) (θ) (x y : A X) :
    soak (soak θ x) y = soak θ (x * y) := by
  rw [mul_comm x y]
  exact Op.assoc _ _ _ hx (.id _) (.id _) rfl rfl (Category.id_comp _) rfl

lemma soak_flood {f : X ⟶ Y} (hy : BRep Y.toPt) (hf : BProper f) (θ y) :
    soak (flood f θ) y = flood f (soak θ (A.pull f y)) :=
  Op.post_thenAs _ _ hf hy (.id _) (.id_vert _) rfl rfl rfl rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Slice
