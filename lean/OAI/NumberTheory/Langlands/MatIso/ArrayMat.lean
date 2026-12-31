module

public import OAI.NumberTheory.Langlands.Sb.ArraySb
public import OAI.NumberTheory.Langlands.MatIso
public import OAI.NumberTheory.Langlands.BiproRat

/-!
# Rational isomorphisms of arrays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.MatIso

open bipro

variable {C : Ac} [QLinear C]
  {I J K : Type*} [Finite I] [Finite J] [Finite K]
  (g : MatIso I J) (E : C)

def iso : IsoA (copies I E) (copies J E) where
  hom := scalar E g.mat
  inv := scalar E g.symm.mat
  hom_inv := by
    classical
    let := Fintype.ofFinite J
    rw [← scalar_mul, mat_symm_mul_mat, scalar_one]
  inv_hom := by
    classical
    let := Fintype.ofFinite I
    rw [← scalar_mul, mat_mul_mat_symm, scalar_one]

theorem iso_hom : (g.iso E).hom = scalar E g.mat := rfl

theorem iso_inv : (g.iso E).inv = scalar E g.symm.mat := rfl

@[simp] theorem iso_refl : (refl I).iso E = IsoA.refl _ := by
  classical
  apply IsoA.ext
  rw [iso_hom, mat_refl, scalar_one]
  rfl

theorem iso_trans (h : MatIso J K) :
    (g.trans h).iso E = (g.iso E).trans (h.iso E) := by
  let := Fintype.ofFinite J
  apply IsoA.ext
  rw [iso_hom, mat_trans, scalar_mul]
  rfl

theorem iso_symm : g.symm.iso E = (g.iso E).symm := rfl

theorem iso_ofEquiv (e : I ≃ J) :
    (ofEquiv e).iso E = copies.reindex E e := by
  classical
  apply IsoA.ext
  apply bipro.ext
  intro j i
  rw [iso_hom, entry_scalar, mat_ofEquiv_apply, copies.reindex, entry, ← Mor.seq_assoc,
    incl_reindex_hom (fun _ => E) e]
  split_ifs with h
  · subst j
    rw [incl_proj, one_smul]
  · rw [incl_proj_ne _ (Ne.symm h), zero_smul]

variable [Abel C] {E : C}

def onCut (V : Sb (copies I E)) : Sb (copies J E) := (g.iso E).sub V

@[simp] theorem refl_onCut (V : Sb (copies I E)) : (refl I).onCut V = V := by
  rw [onCut, iso_refl]
  exact Mor.aid_push _

theorem trans_onCut (h : MatIso J K) (V : Sb (copies I E)) :
    (g.trans h).onCut V = h.onCut (g.onCut V) := by
  rw [onCut, iso_trans, IsoA.trans_sub]; rfl

@[simp] theorem ofEquiv_onCut (e : I ≃ J) (V : Sb (copies I E)) :
    (ofEquiv e).onCut V = V.reindex e := by
  rw [onCut, iso_ofEquiv]; rfl

theorem mem_onCut {J : Type*} [Fintype J] (g : MatIso I J)
    (V : Sb (copies I E)) (x : J → El E) :
    tuple x ∈ g.onCut V ↔ tuple (fun i => ∑ j, g.symm.mat i j • x j) ∈ V := by
  rw [onCut, IsoA.mem_sub, iso_inv, scalar_tuple]

end OAI.NumberTheory.Langlands.MatIso
