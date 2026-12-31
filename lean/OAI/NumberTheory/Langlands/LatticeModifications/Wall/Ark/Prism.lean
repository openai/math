module

public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros
public import OAI.NumberTheory.Langlands.AG.QC.FreeRank
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallMeadow

/-! Equations for agreement in meadow coordinates, as a section. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark

open _root_.CategoryTheory AG Space Set Shape

variable {G : Ground} {ι : Type} [Fintype ι]
  {X : Space G.k} (f g : X ⟶ G.meadow ι)

def panel : (QC.free X ι).Sec where
  eval {A} x := Finsupp.equivFunOnFinite.symm fun i =>
    core.proj G.p _ (f.app x i) - core.proj G.p _ (g.app x i)
  naturality {A B x y} φ h := by
    subst y
    rw [QC.free_map,f.naturality,g.naturality]
    ext i
    simp only [finsuppOver_apply,Finsupp.equivFunOnFinite_symm_apply_apply,map_sub]
    change (core.proj G.p A ≫ φ) (f.app x i) - (core.proj G.p A ≫ φ) (g.app x i) = _
    rw [← core.map_proj]; rfl

lemma panel_zero {K : Type} [Field K] [Algebra G.k K] [PerfectRing K G.p]
    (x : X (CommAlgCat.of G.k K)) :
    point x ⊥ ∈ (panel f g).zeroSet ↔ f.app x = g.app x := by
  rw [QC.Sec.zeroSet_field]
  unfold panel
  constructor
  · intro h
    funext i
    have a := DFunLike.congr_fun h i
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at a
    exact (ConcreteCategory.bijective_of_isIso _).1 (sub_eq_zero.mp a)
  · intro h
    apply Finsupp.ext
    intro i
    simp [h]

omit [Fintype ι] in
lemma meadow_inj {A B : G.Alg} [PerfectRing A G.p] (φ : A ⟶ B)
    (hi : Function.Injective φ) : Function.Injective ((G.meadow ι).map φ) := by
  intro x y h
  funext i
  apply (ConcreteCategory.bijective_of_isIso (core.proj G.p A)).1
  apply hi
  change (core.proj G.p A ≫ φ) _ = (core.proj G.p A ≫ φ) _
  rw [← core.map_proj]
  exact congrArg (core.proj G.p B) (congrFun h i)

/-- The dimension drop bound needed for cuts by meadow-coordinate agreement. -/
def Prism (G : Ground) : Prop :=
  ∀ {X : Space G.k}, Charted X → ∀ {ι : Type} [Fintype ι] (f g : X ⟶ G.meadow ι)
    {y x : X.Pt}, y ≤ x → x ∈ (panel f g).zeroSet →
    ∃ z ∈ (panel f g).zeroSet, y ≤ z ∧ z ≤ x ∧ dimCl y ≤ dimCl z + Fintype.card ι

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
