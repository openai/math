module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Osc.Pool
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Point
public import OAI.NumberTheory.Langlands.AG.SmoothDefs
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Osc.Narrow
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Lifting through the ideal of small elements: spaces -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Osc
open AG Space _root_.CategoryTheory

variable {G : Ground} {F : FieldOver G} {Q : Osc F}
  {A B : G.Alg} {X : Space G.k} {I : Type}

open scoped RingTheory

lemma faucet_spec (g : A ⟶ B) (hg : RingHom.Smooth g.hom.toRingHom)
    (x : A ⟶ Q.poolBall) (z : B ⟶ G.home) (ρ : I → (Q.poolBall ⟶ G.home))
    (test : ∀ a, (∀ i, (ρ i) a = 0) ↔ Q.pnBall a < 1)
    (h : ∀ i, x ≫ ρ i = g ≫ z) :
    ∃ y : B ⟶ Q.poolBall, g ≫ y = x ∧ ∀ i, y ≫ ρ i = z := by
  let := x.hom.toRingHom.toAlgebra
  let := g.hom.toRingHom.toAlgebra
  have : IsScalarTower G.k A Q.poolBall := .of_algebraMap_eq fun a => (x.hom.commutes a).symm
  have : IsScalarTower G.k A B := .of_algebraMap_eq fun a => (g.hom.commutes a).symm
  have : Algebra.Smooth A B := hg
  let J := ⨅ i, RingHom.ker (ρ i).hom
  let π := Ideal.Quotient.mkₐ A J
  have eq (a b : Q.poolBall) : π a = π b ↔ ∀ i, ρ i a = ρ i b := by
    rw [← sub_eq_zero, ← map_sub]
    refine Ideal.Quotient.eq_zero_iff_mem.trans ?_
    simp [J,RingHom.mem_ker,map_sub,sub_eq_zero]
  have mono (a : G.k) (i : I) : ρ i (algebraMap G.k _ a) = a :=
    (ρ i).hom.commutes a
  let w : B →+* (Q.poolBall ⧸ J) :=
    π.toRingHom.comp ((algebraMap G.k _).comp z.hom.toRingHom)

  let f : B →ₐ[A] (Q.poolBall ⧸ J) :=
    { w with commutes' := fun a => (eq (algebraMap G.k _ (z (g a))) (x a)).mpr fun i =>
        (mono _ _).trans (ConcreteCategory.congr_hom (h i).symm a) }
  have ker (a : Q.poolBall) : a ∈ RingHom.ker π ↔ Q.pnBall a < 1 := by
    rw [RingHom.mem_ker,← test,← map_zero π,eq]
    simp
  obtain ⟨y,hy⟩ := smooth_lift π (Ideal.Quotient.mkₐ_surjective _ _) (Q.narrow ker) f
  refine ⟨CommAlgCat.ofHom (y.restrictScalars G.k), ?_, ?_⟩
  · ext a; exact congrArg Subtype.val (y.commutes a)
  · intro i
    ext b
    have t : π (y b) = π (algebraMap G.k _ (z b)) :=
      DFunLike.congr_fun hy b
    exact ((eq _ _).mp t i).trans (mono _ _)

set_option backward.isDefEq.respectTransparency.types false in
public lemma faucet (hx : IsAffine X) {f : Spec B ⟶ X} (hf : Smooth f)
    (x : X Q.poolBall) (z : B ⟶ G.home) (ρ : I → (Q.poolBall ⟶ G.home))
    (test : ∀ a, (∀ i, (ρ i) a = 0) ↔ Q.pnBall a < 1)
    (h : ∀ i, X.map (ρ i) x = f.app z) :
    ∃ y : B ⟶ Q.poolBall, f.app y = x ∧ ∀ i, y ≫ ρ i = z := by
  obtain ⟨A,⟨e⟩⟩ := hx
  let g : A ⟶ B := (f ≫ e.inv).app (𝟙 B)
  have eq : Spec.map g = f ≫ e.inv := ext_spec (Category.comp_id _)
  have hg : Smooth (Spec.map g) := by
    rw [eq]
    exact hf.comp ((OpenImm.of_isIso _).etale.smooth)
  obtain ⟨y,e₁,e₂⟩ := faucet_spec g hg.spec (e.inv.app x) z ρ test (by
    intro i
    change (Spec A).map _ _ = (Spec.map g).app z
    rw [← e.inv.naturality,h,eq,comp_app])
  refine ⟨y,app_injective e.inv ?_, e₂⟩
  rw [← comp_app,← eq]
  exact e₁

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Osc
