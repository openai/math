module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rep.Block
public import OAI.Algebra.Langlands.AlgPerm
public import OAI.NumberTheory.Langlands.FieldSetup
public import OAI.NumberTheory.Langlands.MGL.MatrixGroupBasic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# The matrix of embeddings and the split representation

We view indices as indexing both integral basis columns and embeddings
(not permuting source columns by Frobenius).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Matrix Module _root_.NumberField

namespace Rep

abbrev BI (F : Type) [Field F] [NumberField F] := Fin (finrank ℚ F)

variable (F : Type) [Field F] [NumberField F]

def reindex : Free.ChooseBasisIndex ℤ (𝓞 F) ≃ BI F :=
  Fintype.equivFinOfCardEq (finrank_eq_card_basis (integralBasis F)).symm

def basis : Basis (BI F) ℚ F :=
  (integralBasis F).reindex (reindex F)

end Rep

open Rep

namespace FieldSetup

open Algebra.Langlands

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

lemma splits (x : F) :
    (Polynomial.map (algebraMap ℚ S.E) (minpoly ℚ x)).Splits := by
  obtain ⟨f⟩ := S.emb_nonempty
  rw [← minpoly.algHom_eq f f.injective x]
  exact Normal.splits (by infer_instance) _

def idxEmb : BI F ≃ S.Emb :=
  (Fintype.equivFinOfCardEq (AlgHom.card_of_splits ℚ F S.E S.splits)).symm

def cols : Matrix (BI F) (BI F) S.E :=
  of (fun i j ↦ S.idxEmb i (Rep.basis F j))

lemma cols_det_sq : S.cols.det ^ 2 = NumberField.discr F := by
  classical
  let K := AlgebraicClosure ℚ
  let f : S.E →ₐ[ℚ] K := IsAlgClosed.lift
  let e : BI F ≃ (F →ₐ[ℚ] K) := Equiv.ofBijective (fun i ↦ f.comp (S.idxEmb i)) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro i j h
      exact S.idxEmb.injective (AlgHom.ext fun x ↦ f.injective (DFunLike.congr_fun h x))
    · rw [AlgHom.card]
      exact Fintype.card_fin _
  apply f.injective
  rw [map_pow, map_intCast, RingHom.map_det]
  change (Algebra.embeddingsMatrixReindex ℚ K (Rep.basis F) e)ᵀ.det ^ 2 = _
  rw [det_transpose, ← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two,
    Rep.basis, Basis.coe_reindex, Algebra.discr_reindex, ← NumberField.coe_discr, map_intCast]

def coeff : GL (BI F) S.E :=
  GeneralLinearGroup.mk'' S.cols (by
    rw [isUnit_iff_ne_zero, ← pow_ne_zero_iff (n := 2) (by decide), S.cols_det_sq]
    exact_mod_cast NumberField.discr_ne_zero F)

lemma coeff_apply (i j) :
    S.coeff.val i j = S.idxEmb i (Rep.basis F j) := rfl

/-- Coordinate matrix to the split frame, integral unit for good primes. -/
def B : GL S.Main S.E :=
  blocksL (fun _ ↦ blocksL (fun _ ↦ S.coeff))

lemma B_apply (i j) :
    S.B.val i j =
      if i.1 = j.1 ∧ i.2.1 = j.2.1 then S.idxEmb i.2.2 (Rep.basis F j.2.2) else 0 := by
  rw [B, blocksL_apply, blocksL_apply, coeff_apply, ← ite_and]

def rowPerm (σ : Gal(S.E/ℚ)) : Equiv.Perm (BI F) :=
  S.idxEmb.trans ((algPerm F σ).trans S.idxEmb.symm)

lemma idxEmb_rowPerm (σ : Gal(S.E/ℚ)) (i) :
    S.idxEmb (S.rowPerm σ i) = algPerm F σ (S.idxEmb i) :=
  S.idxEmb.apply_symm_apply _

def colorPerm : Gal(S.E/ℚ) →* Equiv.Perm S.Main where
  toFun σ := Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (S.rowPerm σ))
  map_one' := by
    refine Equiv.ext fun ⟨a,i,j⟩ ↦ Prod.ext rfl (Prod.ext rfl (S.idxEmb.injective ?_))
    exact S.idxEmb_rowPerm 1 _
  map_mul' σ τ := by
    refine Equiv.ext fun ⟨a,i,j⟩ ↦ Prod.ext rfl (Prod.ext rfl (S.idxEmb.injective ?_))
    change S.idxEmb (S.rowPerm (σ*τ) j) = S.idxEmb (S.rowPerm σ (S.rowPerm τ j))
    simp [idxEmb_rowPerm]

lemma colorPerm_apply (σ : Gal(S.E/ℚ)) (i) :
    S.colorPerm σ i = (i.1, i.2.1, S.rowPerm σ i.2.2) := rfl

lemma B_colorPerm (σ : Gal(S.E/ℚ)) (i j) :
    S.B.val (S.colorPerm σ i) j = σ (S.B.val i j) := by
  rw [colorPerm_apply, B_apply, B_apply]
  dsimp only
  split
  · rw [idxEmb_rowPerm, algPerm_apply]
  · exact (map_zero σ).symm

abbrev Rows (R : Type) [CommRing R] := S.Emb → MGL S.n R

variable {R R' : Type} [CommRing R] [CommRing R']

def select : (a : Part) → (S.Rows R × S.Rows R) →* S.Rows R
  | .std => MonoidHom.fst _ _
  | .dual => {
    toFun x := fun σ ↦ MGL.contragredient (x.2 σ)
    map_one' := funext (fun _ ↦ map_one _)
    map_mul' _ _ := funext (fun _ ↦ map_mul _ _ _) }
  | .triv | .extra => 1

def flatten : S.Rows R →* GL (Fin S.n × BI F) R :=
  blocksR.comp {
    toFun g := fun i ↦ g (S.idxEmb i)
    map_one' := rfl
    map_mul' _ _ := rfl }

/-- Split combination of two vertex frames. -/
def splitW : (S.Rows R × S.Rows R) →* GL S.Main R :=
  blocksL.comp (MonoidHom.pi (fun a ↦ S.flatten.comp (S.select a)))

lemma splitW_eq (x : S.Rows R × S.Rows R) :
    S.splitW x = blocksL (fun a ↦ blocksR (fun r ↦ S.select a x (S.idxEmb r))) := rfl


lemma splitW_apply (x : S.Rows R × S.Rows R) (i j) :
    (S.splitW x).val i j = if i.1 = j.1 ∧ i.2.2 = j.2.2 then
      (S.select i.1 x (S.idxEmb i.2.2)).val i.2.1 j.2.1 else 0 := by
  rw [splitW_eq, blocksL_apply, blocksR_apply, ← ite_and]

local notation "mg" => GeneralLinearGroup.map

lemma map_splitW (f : R →+* R') (x : S.Rows R × S.Rows R) :
    mg f (S.splitW x) =
      S.splitW ((fun i ↦ mg f (x.1 i)), (fun i ↦ mg f (x.2 i))) := by
  rw [splitW_eq, splitW_eq, map_blocksL]
  congr 1
  funext a
  rw [map_blocksR]
  congr 1
  funext r
  cases a
  · rfl
  · rfl
  · exact map_one _
  · exact map_one _

lemma det_splitW (x : S.Rows R × S.Rows R) :
    (S.splitW x).val.det =
      (∏ i, (x.1 (S.idxEmb i)).val.det) *
      (∏ i, ((x.2 (S.idxEmb i))⁻¹).val.det) := by
  rw [splitW_eq, det_blocksL]
  have : (Finset.univ : Finset Part) = {.std,.dual,.triv,.extra} := by decide
  rw [this, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
    Finset.prod_insert (by simp), Finset.prod_singleton]
  simp [det_blocksR,select,MGL.contragredient_apply]

end FieldSetup
end OAI.NumberTheory.Langlands.LatticeModifications
