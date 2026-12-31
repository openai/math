module

public import OAI.NumberTheory.Langlands.SU2.Torus
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Matrix model of SU(2)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.SU2
open Matrix
open scoped Quaternion

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

def emb' (x : ℍ) : M :=
  !![⟨x.re, x.imI⟩, ⟨x.imJ, x.imK⟩; ⟨-x.imJ, x.imK⟩, ⟨x.re, -x.imI⟩]

local macro "ext2" : tactic => `(tactic|
  (ext a b : 1; fin_cases a <;> fin_cases b <;> apply Complex.ext))

lemma emb'_mul (x y : ℍ) : emb' (x * y) = emb' x * emb' y := by
  rw [emb', emb', emb', mul_fin_two]
  ext2 <;> simp <;> ring

/-- Standard real-algebra embedding in 2×2 matrices. -/
def emb : ℍ →ₐ[ℝ] M where
  toFun := emb'
  map_zero' := by ext2 <;> simp [emb']
  map_one' := by ext2 <;> simp [emb']
  map_add' x y := by ext2 <;> simp [emb', add_comm]
  map_mul' := emb'_mul
  commutes' r := by
    ext2 <;> simp [emb', algebraMap_eq_diagonal]

lemma emb_eq (x : ℍ) : emb x =
    !![⟨x.re, x.imI⟩, ⟨x.imJ, x.imK⟩; ⟨-x.imJ, x.imK⟩, ⟨x.re, -x.imI⟩] := rfl

@[fun_prop] lemma continuous_emb : Continuous emb :=
  emb.toLinearMap.continuous_of_finiteDimensional

lemma emb_injective : Function.Injective emb := emb.injective

lemma emb_star (x : ℍ) : emb (star x) = star (emb x) := by
  ext2 <;> simp [emb_eq]

@[simp] lemma det_emb (x : ℍ) : (emb x).det = Quaternion.normSq x := by
  rw [emb_eq, det_fin_two_of, Quaternion.normSq_def']
  apply Complex.ext <;> simp [sq] <;> ring

@[simp] lemma trace_emb (x : ℍ) : (emb x).trace = 2 * x.re := by
  rw [trace_fin_two, emb_eq]
  apply Complex.ext <;> simp [two_mul]

def mat : SU2 →ₜ* M where
  toFun u := emb u
  map_one' := map_one emb
  map_mul' _ _ := map_mul emb _ _
  continuous_toFun := continuous_emb.comp continuous_coe

lemma mat_injective : Function.Injective mat := emb_injective.comp coe_injective

@[simp] lemma det_mat (u : SU2) : (mat u).det = 1 := by
  change (emb _).det = 1
  rw [det_emb, normSq_coe, Complex.ofReal_one]

@[simp] lemma trace_mat (u : SU2) : (mat u).trace = 2 * u.re := trace_emb u

lemma mat_inv (u : SU2) : mat u⁻¹ = star (mat u) := by
  change emb ↑(u⁻¹ : SU2) = _
  rw [coe_inv_eq_star, emb_star]
  rfl

@[simp] lemma mat_neg (u : SU2) : mat (-u) = -mat u := map_neg emb (u : ℍ)

lemma mat_torus (z : Circle) :
    mat (torus z) = diagonal ![(z : ℂ), ↑(z⁻¹ : Circle)] := by
  change emb (torus z) = _
  rw [emb_eq, coe_torus, Circle.coe_inv_eq_conj]
  ext2 <;> simp

lemma mat_mem_unitary (u : SU2) : mat u ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, ← mat_inv, ← map_mul, mul_inv_cancel, map_one]

lemma mat_mem_specialUnitary (u : SU2) : mat u ∈ specialUnitaryGroup (Fin 2) ℂ :=
  mem_specialUnitaryGroup_iff.mpr ⟨mat_mem_unitary u, det_mat u⟩

/-- Inclusion into SL₂(ℂ). -/
def toSL : SU2 →ₜ* SpecialLinearGroup (Fin 2) ℂ where
  toFun u := ⟨mat u, det_mat u⟩
  map_one' := Subtype.ext (map_one mat)
  map_mul' _ _ := Subtype.ext (map_mul mat _ _)
  continuous_toFun := mat.continuous.subtype_mk _

@[simp] lemma coe_toSL (u : SU2) : (toSL u : M) = mat u := rfl

open scoped ComplexConjugate

lemma exists_mat {A : M} (h : A ∈ specialUnitaryGroup (Fin 2) ℂ) :
    ∃ u, mat u = A := by
  obtain ⟨hu, hd⟩ := mem_specialUnitaryGroup_iff.mp h
  have hadj : star A = A.adjugate := by
    apply left_inv_eq_right_inv hu.1
    rw [mul_adjugate, hd, one_smul]
  rw [adjugate_fin_two] at hadj
  have h1 : conj (A 0 0) = A 1 1 := congrArg (· 0 0) hadj
  have h2 : conj (A 0 1) = -A 1 0 := congrArg (· 1 0) hadj
  let x : ℍ := ⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩
  have hx : emb x = A := by
    ext2 <;> simp [emb_eq, x, ← h1, ← neg_eq_iff_eq_neg.mpr h2]
  refine ⟨⟨x, of_normSq ?_⟩, hx⟩
  rw [← hx, det_emb] at hd
  exact_mod_cast hd

local notation "S" => specialUnitaryGroup (Fin 2) ℂ

/-- Isomorphism with Mathlib's special unitary group. -/
def equivMatrix : SU2 ≃ₜ* S :=
  let f : SU2 → S := fun u => ⟨mat u, mat_mem_specialUnitary u⟩
  let e : SU2 ≃ S := Equiv.ofBijective f ⟨
    fun _ _ h => mat_injective (congrArg Subtype.val h),
    fun A => (exists_mat A.2).imp fun _ => Subtype.ext⟩
  let h : Continuous e := mat.continuous.subtype_mk _
  ContinuousMulEquiv.mk' (h.homeoOfEquivCompactToT2) fun _ _ => Subtype.ext (map_mul mat _ _)

@[simp] lemma coe_equivMatrix (u : SU2) : ↑(equivMatrix u) = mat u := rfl

end OAI.NumberTheory.Langlands.SU2
