module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Twin
public import OAI.NumberTheory.Langlands.ScalarRing
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.NumberTheory.Langlands.SimpleUnit
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.BiproData.BiproEnd
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Galois test wire

In the finite-additive category on the tensor unit there is the
regular representation of a finite Galois extension of scalars.
If the diagonal relative-position projector acts as identity
on the square of some nonzero input, a coordinate functional
yields the scalar for each element of the extension. Thus the
extension is trivial.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Twin

open CategoryTheory.Langlands

open scoped Ac

@[expose] public section

class Coeff (k : Type*) (C : Ac) [Field k] [Tensor C] where
  val : k ≃+* Mor (tUnit C) (tUnit C)

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {C : Ac} [Tensor C] [Coeff k C] {X Y : C}

scoped instance coeffAlg : Algebra k (Mor X X) :=
  ((tScalarHom X).comp Coeff.val.toRingHom).toAlgebra'
    (fun _ _ => (tScalar_nat ..).symm)

theorem alg_apply (a : k) :
    algebraMap k (Mor X X) a = tScalar (Coeff.val a) X := rfl

def wrAlg (k : Type*) [Field k] [Coeff k C] (X Y : C) :
    Mor X X →ₐ[k] Mor (X ⊗ₒ Y) (X ⊗ₒ Y) where
  toFun f := f ▷ₐ Y
  map_one' := (tRight Y).map_aid _
  map_zero' := (tRight Y).map_zero _ _
  map_add' _ _ := (tRight Y).map_add ..
  map_mul' _ _ := wr_seq ..
  commutes' _ := (tScalar_tensor_left ..).symm

def wlAlg (k : Type*) [Field k] [Coeff k C] (X Y : C) :
    Mor Y Y →ₐ[k] Mor (X ⊗ₒ Y) (X ⊗ₒ Y) where
  toFun f := X ◁ₐ f
  map_one' := (tLeft X).map_aid _
  map_zero' := (tLeft X).map_zero _ _
  map_add' _ _ := (tLeft X).map_add ..
  map_mul' _ _ := wl_seq ..
  commutes' _ := (tScalar_tensor_right ..).symm

def duet (r : F →ₐ[k] Mor X X) :
    Pair k F (Mor (X ⊗ₒ X) (X ⊗ₒ X)) where
  L := (wrAlg k X X).comp r
  R := (wlAlg k X X).comp r
  cross a b := by
    change X ◁ₐ r b ≫ₐ r a ▷ₐ X = r a ▷ₐ X ≫ₐ X ◁ₐ r b
    rw [wl_seq_wr,wr_seq_wl]

end

variable {C : Ac} [Tensor C] {W X Y : C}

section

variable {k : Type*} [Field k] [Coeff k C] {I : Type*} [Fintype I] [DecidableEq I]
variable (p : BiproData (fun _ : I => tUnit C))

private def assemble : Matrix I I (Mor (tUnit C) (tUnit C)) →ₐ[k] Mor p.obj p.obj where
  __ := p.ofMatrixEquiv.toRingHom
  commutes' a := by
    apply p.toMatrix_injective p
    change p.toMatrix p (p.ofMatrix p _) = _
    rw [p.toMatrix_ofMatrix]
    ext j i
    rw [Matrix.algebraMap_matrix_apply,BiproData.toMatrix_apply,
        alg_apply (X := p.obj),tScalar_nat,← Mor.seq_assoc,alg_apply]
    split
    · subst j
      rw [p.diag,Mor.aid_seq]
    · rw [p.off (Ne.symm ‹_›),Mor.zero_seq]

private def regular {F : Type*} [Field F] [Algebra k F] (b : Module.Basis I k F) :
    F →ₐ[k] Mor p.obj p.obj :=
  (assemble p).comp (((Algebra.ofId k _).mapMatrix).comp
    ((LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lmul k F)))

end

variable [Abel C] [Measured C] [TensorMeasured C]

private theorem cancel (f : Mor W X) (t : Mor Y (tUnit C)) (n : t ≠ 0)
    (h : f ⊗ₐ t = 0) : f = 0 := by
  apply faithful_tRight not_isZeroA_tUnit
  apply ((tLeft_exact W).map_epic (Mor.epic_to_tUnit n)).cancel.mp
  rw [AF.map_zero,Mor.seq_zero]
  exact (wl_seq_wr f t).trans h

private theorem proportional (s t : Mor Y (tUnit C)) (n : t ≠ 0)
    (h : s ⊗ₐ t = t ⊗ₐ s) : ∃ d, t ≫ₐ d = s := by
  have z : t.ker.incl ≫ₐ s = 0 := by
    apply cancel _ t n
    have e := congrArg (fun f => t.ker.incl ▷ₐ Y ≫ₐ f) h
    simpa [tMap_seq_tMap ,t.ker_incl_seq] using e
  exact ⟨_, t.exact_ker.seq_desc (Mor.epic_to_tUnit n) s z⟩

variable {k F : Type*} [Field k] [Coeff k C] [Field F] [Algebra k F]

private theorem closed_aux (r : F →ₐ[k] Mor X X)
    (i : Mor Y X) (p : Mor X (tUnit C)) (n : i ≫ₐ p ≠ 0)
    (h : ∀ a, (i ≫ₐ r a) ⊗ₐ (i ≫ₐ p) = i ⊗ₐ ((i ≫ₐ r a) ≫ₐ p)) :
    Function.Surjective (algebraMap k F) := by
  intro a
  have e := congrArg (fun f => f ≫ₐ p ▷ₐ tUnit C) (h a)
  obtain ⟨d,hd⟩ := proportional ((i ≫ₐ r a) ≫ₐ p) _ n (by simpa [tMap_seq_tMap] using e)
  obtain ⟨c,rfl⟩ := (Coeff.val (k := k)).surjective d
  let b := a - algebraMap k F c

  have z : (i ≫ₐ r b) ≫ₐ p = 0 := by
    rw [show r b = _ from map_sub r a (algebraMap k F c), r.commutes, alg_apply,
      Mor.seq_sub,Mor.sub_seq,← hd,Mor.seq_assoc i (tScalar _ X),tScalar_nat,
      tScalar_unit,← Mor.seq_assoc i p,sub_self]
  have z' : i ≫ₐ r b = 0 := by
    apply cancel _ _ n
    simp only [h,z]
    simp
  refine ⟨c,?_⟩
  by_contra ne
  have u : IsUnit b := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm ne))
  have zi : i = 0 :=
    ((Mor.isUnit_iff _).mp (u.map r)).cancel_right.mp (by rw [z',Mor.zero_seq])
  exact n (by rw [zi,Mor.zero_seq])

public theorem trivial_galois [FiniteDimensional k F] [IsGalois k F]
    (test : ∀ X : C, ¬ IsZeroA X → ∀ r : F →ₐ[k] Mor X X,
        ∃ (Y : C) (i : Mor Y X), i ≠ 0 ∧ i ⊗ₐ i ≫ₐ (duet r).lamp 1 = i ⊗ₐ i) :
    Function.Surjective (algebraMap k F) := by
  let I := Fin (Module.finrank k F)
  let p := biproData (fun _ : I => tUnit C)
  have n : ¬ IsZeroA p.obj := by
    intro e
    let j : I := ⟨0, Module.finrank_pos⟩
    apply not_isZeroA_tUnit (C := C)
    change aid (tUnit C) = 0
    simpa [e.eq_from (p.proj j)] using (p.diag j).symm
  let r := regular p (Module.finBasis k F)
  obtain ⟨Y,i,ni,w⟩ := test _ n r
  obtain ⟨j,nj⟩ : ∃ j, i ≫ₐ p.proj j ≠ 0 := by
    by_contra! h
    exact ni (p.ext_in fun j => by rw [h,Mor.zero_seq])
  apply closed_aux r i (p.proj j) nj
  intro a
  have e := ((duet r).tilt 1 a).symm
  change (duet r).lamp 1 ≫ₐ r a ▷ₐ p.obj = (duet r).lamp 1 ≫ₐ p.obj ◁ₐ r a at e
  have h := congrArg (fun f => (i ⊗ₐ i ≫ₐ f) ≫ₐ p.obj ◁ₐ p.proj j) e
  simp only [← Mor.seq_assoc,w] at h
  simpa only [tMap_seq_tMap,Mor.seq_aid] using h

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Twin
