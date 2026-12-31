module

public import OAI.NumberTheory.Langlands.OpBipro
public import OAI.NumberTheory.Langlands.OpSb
public import OAI.NumberTheory.Langlands.Sb.ArraySb
public import OAI.NumberTheory.Langlands.MatIso.ArrayMat

/-!
# Opposite arrays

Annihilator duality intertwines wiring of arrays and inverse transpose.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open bipro

variable {C : Ac} {E : C} {I J K : Type*} [Finite I] [Finite J] [Finite K]

theorem bipro.map_op_opIso {X Y : I → C} (f : ∀ i, Mor (X i) (Y i)) :
    (map f).op ≫ₐ (opIso X).hom =
      (opIso Y).hom ≫ₐ map (fun i => (f i).op) := by
  refine ext_in fun i => ?_
  rw [Mor.seq_assoc, Mor.seq_assoc, opIso_hom_proj, map_proj, ← Mor.seq_assoc,
    opIso_hom_proj, ← Mor.op_seq, incl_map]
  rfl

theorem copies.incl_packProd_inv (E : C) (e : K ≃ I × J) (i : I) (j : J) :
    incl _ (e.symm (i, j)) ≫ₐ (packProd E e).inv = incl (fun _ => E) j ≫ₐ incl (fun _ => copies J E) i := by
  unfold packProd copies.reindex
  rw [IsoA.trans_inv, ← Mor.seq_assoc, incl_reindex_inv, incl_flattenProd_inv]

theorem copies.packProd_op_opIso (E : C) (e : K ≃ I × J) :
    (packProd E e).inv.op ≫ₐ (opIso _).hom =
      (opIso _).hom ≫ₐ map (fun _ => (opIso _).hom) ≫ₐ (packProd E.op e).hom := by
  refine ext_in fun k => ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := e.symm.surjective k
  rw [Mor.seq_assoc, opIso_hom_proj, ← Mor.op_seq, incl_packProd_inv, Mor.op_seq]
  unfold packProd copies.reindex
  rw [IsoA.trans_hom, Mor.seq_assoc, Mor.seq_assoc, Mor.seq_assoc, reindex_hom_proj,
    flattenProd_hom_proj, map_proj_seq, opIso_hom_proj, ← Mor.seq_assoc (opIso _).hom,
    opIso_hom_proj]

namespace MatIso

def invTranspose (g : MatIso I J) : MatIso I J where
  mat := g.invMat.transpose
  invMat := g.mat.transpose
  mat_inverse := by intros; rw [← Matrix.transpose_mul, mat_inverse, Matrix.transpose_one]
  inverse_mat := by intros; rw [← Matrix.transpose_mul, inverse_mat, Matrix.transpose_one]

@[simp] theorem invTranspose_invTranspose (g : MatIso I J) :
    g.invTranspose.invTranspose = g := rfl

theorem Unimod.invTranspose {g : MatIso I J} (h : g.Unimod) :
    g.invTranspose.Unimod := ⟨fun j i => h.2 i j, fun j i => h.1 i j⟩

theorem op_opIso [QLinear C] (g : MatIso I J) (E : C) :
    (g.iso E).inv.op ≫ₐ (opIso _).hom =
      (opIso _).hom ≫ₐ (g.invTranspose.iso E.op).hom := by
  refine op_seq_opIso _ _ fun j i => ?_
  rw [iso_inv, iso_hom, entry_scalar, entry_scalar]
  rfl

end MatIso

namespace Sb

variable [Abel C] [Abel C.op] {X : I → C}

def arrayOp (V : Sb (bipro X)) : Sb (bipro fun i => (X i).op) :=
  (opIso X).hom.push V.op

theorem arrayOp_prodPi (V : ∀ i, Sb (X i)) :
    (prodPi V).arrayOp = prodPi (fun i => (V i).op) := by
  have h : (bipro.map (fun i => (V i).proj)).ker = prodPi V := by simp [ker_map]
  rw [arrayOp, ← h, op_ker, ← Mor.range_seq, map_op_opIso, Mor.range_seq,
    (opIso _).hom_epic.range, Mor.push_top, range_map]
  simp only [op_eq_range]

theorem arrayOp_packProd (V : I → Sb (copies J E)) (e : K ≃ I × J) :
    (packProd V e).arrayOp = packProd (fun i => (V i).arrayOp) e := by
  rw [arrayOp]
  change Mor.push _ ((copies.packProd E e).hom.push _).op = _
  rw [IsoA.push_eq_pull (C := C), op_pull, ← Mor.seq_push, copies.packProd_op_opIso, Mor.seq_push,
    Mor.seq_push, ← arrayOp, arrayOp_prodPi, push_prodPi]
  rfl

theorem arrayOp_tile (V : Sb (copies J E)) (e : K ≃ I × J) :
    (V.tile e).arrayOp = V.arrayOp.tile e :=
  arrayOp_packProd _ _

theorem arrayOp_onCut [QLinear C] (V : Sb (copies I E)) (g : MatIso I J) :
    (g.onCut V).arrayOp = g.invTranspose.onCut V.arrayOp := by
  change Mor.push _ ((g.iso E).hom.push _).op = _
  rw [IsoA.push_eq_pull (C := C), op_pull, ← Mor.seq_push, MatIso.op_opIso, Mor.seq_push]
  rfl

end OAI.NumberTheory.Langlands.Sb
