module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import OAI.NumberTheory.Transcendence.Groups.RSys.Category
public import OAI.NumberTheory.Transcendence.Groups.RSys.Reindex

/-!
# The symmetric monoidal category on a tensor-closed predicate

For tensor products we use the obvious pair indexing (so the associator
is nontrivial). Hom values tensor by Kronecker product, and monoidal
constraint morphisms are given by basis permutations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys.Pred

open CategoryTheory Matrix MonoidalCategory
open scoped Kronecker

variable {K : IntermediateField ℚ ℂ} {I : Type*} {p : Pred K I}
variable {X Y Z W : p.Obj}

open MatrixApprox

/-- Isomorphism from reindexing the bases. -/
def isoOfReindex (e : X.idx ≃ Y.idx) (h : X.sys.reindex e = Y.sys) : X ≅ Y where
  hom := ⟨basisMap ℂ e, h ▸ isHom_reindex X.sys e⟩
  inv := ⟨basisMap ℂ e.symm, by
    have h' := (reindex_eq_iff_eq_reindex_symm _ _ _).mp h
    rw [h']
    exact isHom_reindex _ _⟩
  hom_inv_id := Hom.ext (basisMap_symm_mul e)
  inv_hom_id := Hom.ext (basisMap_mul_symm e)

lemma isoOfReindex_hom_val (e : X.idx ≃ Y.idx) (h : X.sys.reindex e = Y.sys) :
    (isoOfReindex e h).hom.val = basisMap ℂ e := rfl

lemma isoOfReindex_inv_val (e : X.idx ≃ Y.idx) (h : X.sys.reindex e = Y.sys) :
    (isoOfReindex e h).inv.val = basisMap ℂ e.symm := rfl

lemma isoOfReindex_hom_dR (e : X.idx ≃ Y.idx) (h : X.sys.reindex e = Y.sys) :
    X.sys.dR Y.sys (isoOfReindex e h).hom.val = basisMap ℂ e := by
  rw [isoOfReindex_hom_val, ← h]
  exact dR_reindex _ _

variable [hp : Fact p.TensorClosed]

/-- Tensor product object. -/
abbrev tensor (X Y : p.Obj) : p.Obj :=
  ⟨_, hp.out.tens X.prop Y.prop⟩

/-- Tensor product of morphisms. -/
abbrev tensorMap (f : X ⟶ Y) (g : Z ⟶ W) : tensor X Z ⟶ tensor Y W :=
  ⟨_, f.property.tens g.property⟩

instance : MonoidalCategoryStruct p.Obj where
  tensorObj := tensor
  tensorHom := tensorMap
  whiskerLeft X _ _ f := tensorMap (𝟙 X) f
  whiskerRight f Y := tensorMap f (𝟙 Y)
  tensorUnit := ⟨_, hp.out.unit⟩
  associator _ _ _ := isoOfReindex (.prodAssoc ..) (reindex_prodAssoc ..)
  leftUnitor X := isoOfReindex (.punitProd _) X.sys.reindex_punitProd
  rightUnitor X := isoOfReindex (.prodPUnit _) X.sys.reindex_prodPUnit

lemma tensor_idx (X Y : p.Obj) : (X ⊗ Y).idx = (X.idx × Y.idx) := rfl
lemma tensorUnit_idx : (𝟙_ p.Obj).idx = Unit := rfl
lemma tensor_sys (X Y : p.Obj) : (X ⊗ Y).sys = X.sys.tens Y.sys := rfl
lemma tensorUnit_sys : (𝟙_ p.Obj).sys = unit K I := rfl

lemma tensorHom_val (f : X ⟶ Y) (g : Z ⟶ W) :
    (f ⊗ₘ g).val = f.val ⊗ₖ g.val := rfl

lemma whiskerLeft_val (X : p.Obj) (f : Y ⟶ Z) :
    (X ◁ f).val = (1 : Matrix X.idx X.idx ℂ) ⊗ₖ f.val := rfl

lemma whiskerRight_val (f : X ⟶ Y) (Z : p.Obj) :
    (f ▷ Z).val = f.val ⊗ₖ (1 : Matrix Z.idx Z.idx ℂ) := rfl

lemma associator_hom_val (X Y Z : p.Obj) :
    (α_ X Y Z).hom.val = basisMap ℂ (Equiv.prodAssoc X.idx Y.idx Z.idx) := rfl

lemma associator_inv_val (X Y Z : p.Obj) :
    (α_ X Y Z).inv.val = basisMap ℂ (Equiv.prodAssoc X.idx Y.idx Z.idx).symm := rfl

lemma leftUnitor_hom_val (X : p.Obj) :
    (λ_ X).hom.val = basisMap ℂ (Equiv.punitProd X.idx) := rfl

lemma leftUnitor_inv_val (X : p.Obj) :
    (λ_ X).inv.val = basisMap ℂ (Equiv.punitProd X.idx).symm := rfl

lemma rightUnitor_hom_val (X : p.Obj) :
    (ρ_ X).hom.val = basisMap ℂ (Equiv.prodPUnit X.idx) := rfl

lemma rightUnitor_inv_val (X : p.Obj) :
    (ρ_ X).inv.val = basisMap ℂ (Equiv.prodPUnit X.idx).symm := rfl

lemma basisMap_kronecker {R : Type*} [Semiring R] {a b c d : Type*} (f : a → b) (g : c → d) :
    basisMap R f ⊗ₖ basisMap R g = basisMap R (Prod.map f g) := by
  classical
  ext ⟨i, j⟩ ⟨k, l⟩
  by_cases h : i = f k <;> simp [basisMap_apply, h]

instance : MonoidalCategory p.Obj :=
  .ofTensorHom
    (fun _ _ => Hom.ext one_kronecker_one)
    (by intros; rfl)
    (by intros; rfl)
    (fun _ _ _ _ => Hom.ext (mul_kronecker_mul ..).symm)
    (by
      intros
      apply Hom.ext
      rw [comp_val, comp_val, associator_hom_val, associator_hom_val, basisMap_mul, mul_basisMap]
      ext
      exact _root_.mul_assoc ..)
    (by
      intro A B f
      apply Hom.ext
      rw [comp_val, comp_val, leftUnitor_hom_val, leftUnitor_hom_val, basisMap_mul, mul_basisMap,
        tensorHom_val, id_val]
      ext i j
      change (1 : Matrix Unit Unit ℂ) () () * f.val i j.2 = f.val i j.2
      rw [Matrix.one_apply_eq, one_mul])
    (by
      intro A B f
      apply Hom.ext
      rw [comp_val, comp_val, rightUnitor_hom_val, rightUnitor_hom_val, basisMap_mul, mul_basisMap,
        tensorHom_val, id_val]
      ext i j
      change f.val i j.1 * (1 : Matrix Unit Unit ℂ) () () = f.val i j.1
      rw [Matrix.one_apply_eq, mul_one])
    (by
      intros
      apply Hom.ext
      simp only [comp_val, tensorHom_val, id_val, associator_hom_val, ← basisMap_id,
        basisMap_kronecker, ← basisMap_comp]
      rfl)
    (by
      intros
      apply Hom.ext
      simp only [comp_val, tensorHom_val, id_val, associator_hom_val, leftUnitor_hom_val,
        rightUnitor_hom_val, ← basisMap_id, basisMap_kronecker, ← basisMap_comp]
      rfl)

instance : SymmetricCategory p.Obj where
  braiding _ _ := isoOfReindex (Equiv.prodComm ..) (reindex_prodComm ..)
  braiding_naturality_right _ _ _ _ := by
    apply Hom.ext
    rw [comp_val, comp_val, isoOfReindex_hom_val, isoOfReindex_hom_val, basisMap_mul, mul_basisMap]
    ext
    exact mul_comm ..
  braiding_naturality_left _ _ := by
    apply Hom.ext
    rw [comp_val, comp_val, isoOfReindex_hom_val, isoOfReindex_hom_val, basisMap_mul, mul_basisMap]
    ext
    exact mul_comm ..
  hexagon_forward _ _ _ := by
    apply Hom.ext
    simp only [comp_val, whiskerLeft_val, whiskerRight_val, associator_hom_val,
      isoOfReindex_hom_val, ← basisMap_id, basisMap_kronecker, ← basisMap_comp]
    rfl
  hexagon_reverse _ _ _ := by
    apply Hom.ext
    simp only [comp_val, whiskerLeft_val, whiskerRight_val, associator_inv_val,
      isoOfReindex_hom_val, ← basisMap_id, basisMap_kronecker, ← basisMap_comp]
    rfl
  symmetry X Y := Hom.ext (basisMap_symm_mul (Equiv.prodComm X.idx Y.idx))

lemma braiding_hom_val (X Y : p.Obj) :
    (β_ X Y).hom.val = basisMap ℂ (Equiv.prodComm X.idx Y.idx) := rfl

lemma braiding_inv_val (X Y : p.Obj) :
    (β_ X Y).inv.val = basisMap ℂ (Equiv.prodComm X.idx Y.idx).symm := rfl

instance : MonoidalPreadditive p.Obj where
  whiskerLeft_zero := Hom.ext (kronecker_zero _)
  zero_whiskerRight := Hom.ext (zero_kronecker _)
  whiskerLeft_add _ _ := Hom.ext (kronecker_add ..)
  add_whiskerRight _ _ := Hom.ext (add_kronecker ..)

instance : MonoidalLinear ℚ p.Obj where
  whiskerLeft_smul _ _ _ _ _ := Hom.ext (kronecker_smul ..)
  smul_whiskerRight _ _ _ _ _ := Hom.ext (smul_kronecker ..)

variable {q : Pred K I} [Fact q.TensorClosed] (h : p ≤ q)

instance : (inclusion h).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := .refl _
      μIso := fun _ _ => .refl _
      μIso_hom_natural_left := by
        intros
        simp only [Iso.refl_hom, Category.comp_id,
          Category.id_comp]
        rfl
      μIso_hom_natural_right := by
        intros
        simp only [Iso.refl_hom, Category.comp_id,
          Category.id_comp]
        rfl
      associativity := by
        intros
        simp only [Iso.refl_hom, id_whiskerRight, whiskerLeft_id,
          Category.comp_id, Category.id_comp]
        rfl
      left_unitality := by
        intros
        simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp]
        rfl
      right_unitality := by
        intros
        simp only [Iso.refl_hom, whiskerLeft_id, Category.id_comp]
        rfl }

open Functor.LaxMonoidal Functor.OplaxMonoidal

lemma inclusion_ε : ε (inclusion h) = 𝟙 _ := rfl
lemma inclusion_μ (X Y : p.Obj) : μ (inclusion h) X Y = 𝟙 _ := rfl
lemma inclusion_η : η (inclusion h) = 𝟙 _ := rfl
lemma inclusion_δ (X Y : p.Obj) : δ (inclusion h) X Y = 𝟙 _ := rfl

instance : (inclusion h).Braided where
  braided _ _ := by rw [inclusion_μ, inclusion_μ, Category.comp_id, Category.id_comp]; rfl

end OAI.NumberTheory.Transcendence.Groups.RSys.Pred
