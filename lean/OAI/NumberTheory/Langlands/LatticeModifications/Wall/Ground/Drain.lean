module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import OAI.NumberTheory.Langlands.AG.CoreAffine
import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Universal zero of a parameter -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground

open AG Space _root_.CategoryTheory Polynomial
variable (G : Ground) {A B C : G.Alg}

lemma zero_map (f : A ⟶ B) :
    G.line.map f (0 : G.Coord A) = (0 : G.Coord B) :=
  map_zero (core.map G.p f).hom

private def poly : G.Alg := CommAlgCat.of _ (Polynomial G.k)

private def evalLine : (Spec G.poly).onCore G.p ⟶ G.line where
  app {A} φ := (show G.poly ⟶ core G.p A from φ) X
  naturality _ _ := rfl

lemma isAffine_line : IsAffine G.line := by
  have : IsIso G.evalLine := (Space.isIso_iff_bijective _).mpr fun A => by
    constructor
    · intro f g h
      exact CommAlgCat.hom_ext (Polynomial.algHom_ext h)
    · intro x
      change G.Coord A at x
      exact ⟨CommAlgCat.ofHom (aeval x), aeval_X x⟩
  have q := IsAffine.spec G.poly
  have := q.isIso_corePerfection G.p
  exact (q.perfection G.p).of_iso ((asIso (corePerfection ..)).symm ≪≫ asIso G.evalLine)


lemma drain (t : G.line A) :
    ∃ (B : G.Alg) (φ : A ⟶ B), G.line.map φ t = (0 : G.Coord B) ∧
      ∀ (C) (f : A ⟶ C), G.line.map f t = (0 : G.Coord C) → ∃ g, φ ≫ g = f := by
  obtain ⟨B, ⟨e⟩⟩ := IsAffine.of_pullback (pb.isPullback (ofPoint t) G.origin)
    (.spec _) .pt G.isAffine_line
  let u := e.hom.app (𝟙 B)
  refine ⟨B,u.val.1,u.property,?_⟩
  intro C f h
  let z : pb (ofPoint t) G.origin C := ⟨(f,()),h⟩
  let g : B ⟶ C := e.inv.app z
  refine ⟨g,?_⟩
  have hz : (pb (ofPoint t) G.origin).map g u = z := by
    erw [show u = e.hom.app _ from rfl, ← e.hom.naturality]
    change (e.inv ≫ e.hom).app z = _
    rw [e.inv_hom_id]
    rfl
  exact congrArg (fun x => x.val.1) hz

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground

