import OAI.Geometry.ExoticSphere.JetBounds.Characterization
import OAI.RepresentationTheory.Algebraic.TensorWords
import OAI.RepresentationTheory.Graded.CofreeComparison
import OAI.RepresentationTheory.Graded.MatrixTensor

/-!
The jet model on tensor words and the faithful functor forgetting its coefficients.
-/

namespace OAI.RepresentationTheory.Graded

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

open Algebraic.GL2 OAI.Geometry.ExoticSphere.AnnularWords

def wordRep (x : Geometry.ExoticSphere.JetBounds.Label) : MatrixModule (GL2.coord True) where
  indices := x.cols
  matrixRep :=
    { m := act x
      one' := (wordMat x).one'
      mul := act_mul x
      regular := fun i j => by rw [show GL2.coord True = wordCoordinates .lifted by simp [wordCoordinates]]; exact (wordMat x).regular i j }

theorem wordRep_matrix (x : Geometry.ExoticSphere.JetBounds.Label) (g : G) :
    (wordRep x).m g = act x g := rfl

theorem wordRep_scalar (x y : Geometry.ExoticSphere.JetBounds.Label) (f : RepHom x y) :
    f ∈ (wordRep x).scalar (wordRep y) ↔ Intertwines x y f :=
  MatrixModule.mem_scalar ..

def wordRepAppend (x y : Geometry.ExoticSphere.JetBounds.Label) :
    IdentifiesRep (diagonal G) ((wordRep x).externalTensor (wordRep y)) (wordRep (x.append y)) where
  idx := appendEquiv x y
  m g i j := by rw [wordRep_matrix,act_cat]; exact reindexedKron_apply (appendEquiv x y) (appendEquiv x y) (act x g) (act y g) i j

namespace ReductiveAction

variable {N : Type} [Group N] {R : DilationGroup N} (J : ReductiveAction R (GL2.coord True))

abbrev wordCategory (p : Prop) :
    CategoryTheory.BigradedDG.Morita.IndexedCategory Geometry.ExoticSphere.JetBounds.Label :=
  (J.equivariantDGA p).homCategory wordRep

def wordProduct :
    CategoryTheory.BigradedDG.Morita.DGFunctor (J.wordCategory True ⊠ J.wordCategory True)
      (J.wordCategory True) :=
  (J.equivariantDGA True).tensorFunctor (R.form_super True trivial)
    (fun q => q.1.append q.2) (fun q => wordRepAppend q.1 q.2)

def forgetCoefficients (p : Prop) {x y : Geometry.ExoticSphere.JetBounds.Label} :
    (J.wordCategory p).cohomHom x y →ₗ[ℂ] RepHom x y :=
  ((wordRep x).scalar (wordRep y)).subtype ∘ₗ
    (wordRep x).applyAugmentation (wordRep y) (J.gradedAugmentation p)

theorem forgetCoefficients_val (p : Prop) {x y : Geometry.ExoticSphere.JetBounds.Label}
    (u : (J.wordCategory p).cohomHom x y) :
    J.forgetCoefficients p u = ((wordRep x).applyAugmentation (wordRep y)
        (J.gradedAugmentation p) u).val := rfl

theorem forgetCoefficients_faithful (p : Prop) {x y : Geometry.ExoticSphere.JetBounds.Label}
    (u : (J.wordCategory p).cohomHom x y)
    (h : CategoryTheory.BigradedDG.Morita.Homogeneous 0 u) (e : J.forgetCoefficients p u = 0) : u =
      0 := by
  have h0 : (wordRep x).applyAugmentation (wordRep y) (J.gradedAugmentation p) u = 0 :=
    Subtype.ext e
  have t :=
    MatrixModule.scalarClass_applyAugmentation (wordRep x) (wordRep y) (J.gradedAugmentation p)
      (x := u) h
  rw [h0, map_zero] at t
  exact t.symm

theorem forgetCoefficients_range (p : Prop) (x y : Geometry.ExoticSphere.JetBounds.Label)
    (f : RepHom x y) :
    Intertwines x y f ↔ ∃ u, CategoryTheory.BigradedDG.Morita.Homogeneous 0 u ∧
      J.forgetCoefficients p u = f := by
  rw [← wordRep_scalar]
  constructor
  · intro hf
    let M : (wordRep x).scalar (wordRep y) := ⟨f, hf⟩
    exact ⟨_, (wordRep x).scalarClass_gr (wordRep y) (J.equivariantDGA p) M, congrArg Subtype.val
      ((wordRep x).applyAugmentation_scalarClass (wordRep y) (J.gradedAugmentation p) M)⟩
  · rintro ⟨u, -, rfl⟩
    exact ((wordRep x).applyAugmentation (wordRep y) (J.gradedAugmentation p) u).property

theorem forgetCoefficients_zero (p : Prop) {x y : Geometry.ExoticSphere.JetBounds.Label}
    (u : (J.wordCategory p).cohomHom x y)
    {d : Degree} (hd : d ≠ 0) (h : CategoryTheory.BigradedDG.Morita.Homogeneous d u) :
      J.forgetCoefficients p u = 0 :=
  congrArg Subtype.val ((wordRep x).applyAugmentation_zero (wordRep y) (J.gradedAugmentation p) hd
      (x := u) h)

def jetModel : Geometry.ExoticSphere.JetBounds.TensorModel where
  dg := J.wordCategory True
  product := CategoryTheory.BigradedDG.Morita.toQuasiFunctor J.wordProduct
  forgetCoefficients := J.forgetCoefficients True
  faithfully := J.forgetCoefficients_faithful True
  range := J.forgetCoefficients_range True
  gr := J.forgetCoefficients_zero True

end ReductiveAction

end

end OAI.RepresentationTheory.Graded
