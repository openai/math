module

public import OAI.NumberTheory.Langlands.WD.EndOp
public import OAI.NumberTheory.Langlands.WD.Class

/-!
# Endpoints on isomorphism classes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

namespace Class

variable {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
  (A : WD k W) (x y : Class k W) (f : W' →* W) (hf : Compatible f)
  {ι : Type*} (s : Finset ι) (v : ι → Class k W)

def ker := x.out.ker.cl

@[simp] theorem ker_cl : A.cl.ker = A.ker.cl := A.out_cl.ker.cl

@[simp] theorem ker_zero : (0 : Class k W).ker = 0 := by
  rw [← cl_zero, ker_cl, ← FRep.cl_zero, FRep.cl_eq_iff]
  simp

@[simp] theorem ker_one : (1 : Class k W).ker = 1 := by
  rw [← cl_one, ker_cl]
  exact (ker_ofZero 1 FRep.openKer_one).cl

@[simp] theorem ker_add : (x + y).ker = x.ker + y.ker := by
  cases x; cases y; simp only [← cl_prod, ker_cl, ← FRep.cl_prod]
  exact (ker_prod ..).cl

@[simp] theorem ker_comp : (x.comp f hf).ker = x.ker.comp f := by
  cases x; simp only [← cl_comp, ker_cl, WD.ker_comp, FRep.cl_comp]

def kerHom : Class k W →+ FRep.Class k W :=
  ⟨⟨ker, ker_zero⟩, ker_add⟩

@[simp] theorem ker_sum : (∑ i ∈ s, v i).ker = ∑ i ∈ s, (v i).ker :=
  map_sum kerHom v s

@[simp] theorem ker_nsmul (n : ℕ) : (n • x).ker = n • x.ker :=
  map_nsmul kerHom _ _

def coinv := x.out.coinv.cl

@[simp] theorem coinv_cl : A.cl.coinv = A.coinv.cl := A.out_cl.coinv.cl

@[simp] theorem coinv_zero : (0 : Class k W).coinv = 0 := by
  rw [← cl_zero, coinv_cl, ← FRep.cl_zero, FRep.cl_eq_iff]
  simp

@[simp] theorem coinv_one : (1 : Class k W).coinv = 1 := by
  rw [← cl_one, coinv_cl]
  exact (coinv_ofZero 1 FRep.openKer_one).cl

@[simp] theorem coinv_add : (x + y).coinv = x.coinv + y.coinv := by
  cases x; cases y; simp only [← cl_prod, coinv_cl, ← FRep.cl_prod]
  exact (coinv_prod ..).cl

@[simp] theorem coinv_comp : (x.comp f hf).coinv = x.coinv.comp f := by
  cases x; simp only [← cl_comp, coinv_cl, WD.coinv_comp, FRep.cl_comp]

def coinvHom : Class k W →+ FRep.Class k W :=
  ⟨⟨coinv, coinv_zero⟩, coinv_add⟩

@[simp] theorem coinv_sum : (∑ i ∈ s, v i).coinv = ∑ i ∈ s, (v i).coinv :=
  map_sum coinvHom v s

@[simp] theorem coinv_nsmul (n : ℕ) : (n • x).coinv = n • x.coinv :=
  map_nsmul coinvHom _ _

@[simp] theorem ker_dual : x.dual.ker = x.coinv.dual := by
  cases x; rw [← cl_dual, ker_cl, coinv_cl, ← FRep.cl_dual]
  exact (WD.ker_dual ..).cl

@[simp] theorem coinv_dual : x.dual.coinv = x.ker.dual := by
  cases x; rw [← cl_dual, ker_cl, coinv_cl, ← FRep.cl_dual]
  exact (WD.coinv_dual ..).cl

end Class

variable {ι : Type} [Finite ι] (X : ι → WD k W)

theorem ker_pi : (pi X).ker.Iso (FRep.pi fun i => (X i).ker) := by
  let := Fintype.ofFinite ι
  simp only [← FRep.cl_eq_iff, ← Class.ker_cl, cl_pi, FRep.cl_pi, Class.ker_sum]

theorem coinv_pi : (pi X).coinv.Iso (FRep.pi fun i => (X i).coinv) := by
  let := Fintype.ofFinite ι
  simp only [← FRep.cl_eq_iff, ← Class.coinv_cl, cl_pi, FRep.cl_pi, Class.coinv_sum]

end OAI.NumberTheory.Langlands.WD
