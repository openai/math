module

public import OAI.Analysis.MatrixBoosts
public import OAI.NumberTheory.Transcendence.Shared.TensorPower

/-!
# Axes of the Boolean cube

Vertices count zero coordinates as degree. Each edge has two endpoint
labels whose degrees differ by one. The raising matrix along an raisingAxis
is a repeated two-coordinate block in the endpoint ordering.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix OAI.Analysis

/-! ## Motion in blocks -/

section

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma circularExponential_submatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (e : κ ≃ ι) (δ : ℝ) (ζ : Circle) :
    (circularExponential (A.submatrix e e) δ ζ).val = (circularExponential A δ ζ).val.submatrix e e := by
  let E := reindexAlgEquiv ℂ ℂ e.symm
  have hE : Continuous E := continuous_id.matrix_submatrix _ _
  symm
  exact NormedSpace.map_exp E hE _

lemma circularExponential_blockDiagonal {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (A : ∀ i, Matrix (κ i) (κ i) ℂ) (δ : ℝ) (ζ : Circle) :
    (circularExponential (blockDiagonal' A) δ ζ).val = blockDiagonal' (fun i => (circularExponential (A i) δ ζ).val) := by
  rw [val_circularExponential, ← blockDiagonal'_smul, star_eq_conjTranspose,
    blockDiagonal'_conjTranspose, ← blockDiagonal'_add, ← blockDiagonal'_smul,
    exp_blockDiagonal']
  refine congrArg _ (funext fun i => ?_)
  exact NormedSpace.map_exp (Pi.evalRingHom _ i) (continuous_apply i) _

end

namespace BooleanCube

open Finset TPower

abbrev Vertex (d : ℕ) := Fin d → Fin 2

variable {d : ℕ}

/-- Edges parallel to a fixed axis of the cube. -/
abbrev Edge (i : Fin d) := {j // j ≠ i} → Fin 2

abbrev Endpoints (i : Fin d) := Σ _ : Edge i, Fin 2

/-- Recover the cube vertex from its edge and endpoint along a fixed axis. -/
def edgeEndpointEquiv (i : Fin d) : Endpoints i ≃ Vertex d :=
  (Equiv.sigmaEquivProd _ _).trans ((Equiv.prodComm _ _).trans (Equiv.piSplitAt i (fun _ => Fin 2)).symm)

lemma edgeEndpointEquiv_self (i : Fin d) (e : Edge i) (k) : edgeEndpointEquiv i ⟨e,k⟩ i = k :=
  congrArg (fun p : Endpoints i => (p.2 : Fin 2)) ((edgeEndpointEquiv i).symm_apply_apply ⟨e,k⟩)

lemma edgeEndpointEquiv_other (i : Fin d) (e : Edge i) (k) (j : {j // j ≠ i}) :
    edgeEndpointEquiv i ⟨e,k⟩ j = e j :=
  congrArg (fun p : Endpoints i => p.1 j) ((edgeEndpointEquiv i).symm_apply_apply ⟨e,k⟩)

/-- Degree = number of coordinates equal to zero. -/
def degree (v : Vertex d) : Fin (d+1) :=
  ⟨∑ j, if v j = 0 then 1 else 0, Nat.lt_succ_of_le (by
    rw [sum_boole, Nat.cast_id]
    exact (card_filter_le _ _).trans (by simp))⟩

lemma degree_edge_zero (i : Fin d) (e : Edge i) :
    (degree (edgeEndpointEquiv i ⟨e,0⟩)).val = (degree (edgeEndpointEquiv i ⟨e,1⟩)).val + 1 := by
  have val (k) : (degree (edgeEndpointEquiv i ⟨e,k⟩)).val =
      (if k = 0 then 1 else 0) + ∑ j, if e j = 0 then 1 else 0 := by
    dsimp only [degree]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i, edgeEndpointEquiv_self]
    simp only [edgeEndpointEquiv_other]
  rw [val, val]
  simp [add_comm]

lemma exists_degree_edge (i : Fin d) (e : Edge i) :
    ∃ j : Fin d, degree (edgeEndpointEquiv i ⟨e,0⟩) = j.succ ∧ degree (edgeEndpointEquiv i ⟨e,1⟩) = j.castSucc := by
  have h := degree_edge_zero i e
  exact ⟨⟨(degree (edgeEndpointEquiv i ⟨e,1⟩)).val, by omega⟩, Fin.ext h, rfl⟩

/-- Canonical path through all degrees. -/
def degreePath (j : Fin (d+1)) : Vertex d := fun i => if i.val < j.val then 0 else 1

lemma degreePath_step (i : Fin d) : ∃ e : Edge i,
    edgeEndpointEquiv i ⟨e,0⟩ = degreePath i.succ ∧ edgeEndpointEquiv i ⟨e,1⟩ = degreePath i.castSucc := by
  let e : Edge i := fun j => degreePath i.castSucc j
  refine ⟨e,?_,?_⟩
  · funext j
    by_cases hj : j = i
    · simp [hj, edgeEndpointEquiv_self, degreePath]
    refine (edgeEndpointEquiv_other i e 0 ⟨j,hj⟩).trans ?_
    change degreePath i.castSucc j = degreePath i.succ j
    unfold degreePath
    congr 1
    exact propext (show j.val < i.val ↔ j.val < i.val+1 by omega)
  · funext j
    by_cases hj : j = i
    · simp [hj, edgeEndpointEquiv_self, degreePath]
    exact edgeEndpointEquiv_other i e 1 ⟨j,hj⟩

lemma degree_degreePath (j : Fin (d+1)) : degree (degreePath j) = j := by
  induction j using Fin.induction with
  | zero => simp [degree, degreePath]
  | succ i ih =>
    obtain ⟨e,a,b⟩ := degreePath_step i
    apply Fin.ext
    rw [← a, degree_edge_zero, b, ih]
    rfl

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

lemma slot_blocks (i : Fin d) (A : M) :
    (slot i A).submatrix (edgeEndpointEquiv i) (edgeEndpointEquiv i) =
    blockDiagonal' (fun _ : Edge i => A) := by
  ext ⟨e,k⟩ ⟨e',k'⟩
  rw [submatrix_apply, slot_apply', edgeEndpointEquiv_self, edgeEndpointEquiv_self]
  simp only [Matrix.one_apply, prod_ite_zero, prod_const_one]
  have h : (∀ j ∈ univ.erase i, edgeEndpointEquiv i ⟨e,k⟩ j = edgeEndpointEquiv i ⟨e',k'⟩ j) ↔ e = e' := by
    constructor
    · intro hh
      funext j
      rw [← edgeEndpointEquiv_other i e k j, ← edgeEndpointEquiv_other i e' k' j]
      exact hh _ (mem_erase.mpr ⟨j.property,mem_univ _⟩)
    · rintro rfl j hj
      exact (edgeEndpointEquiv_other i e k ⟨_,(mem_erase.mp hj).1⟩).trans (edgeEndpointEquiv_other i e k' _).symm
  by_cases he : e = e'
  · rw [ite_eq_left (h.mpr he), he, blockDiagonal'_apply_eq, mul_one]
  rw [ite_eq_right (mt h.mp he), blockDiagonal'_apply_ne _ _ _ he, mul_zero]

lemma slot_diagonal (i : Fin d) (f : Fin 2 → ℂ) :
    slot i (diagonal f) = diagonal (fun v => f (v i)) := by
  ext v w
  rw [slot_apply', diagonal_apply, diagonal_apply]
  by_cases h : v = w
  · rw [h]; simp
  rw [ite_eq_right h]
  split
  · rename_i hi
    apply mul_eq_zero_of_right
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    have hji : j ≠ i := by rintro rfl; contradiction
    exact prod_eq_zero (mem_erase.mpr ⟨hji,mem_univ _⟩) (by simp [hj])
  · rw [zero_mul]

/-- The degree-one matrix that raises along a single cube axis. -/
def raisingAxis (i : Fin d) : Matrix (Vertex d) (Vertex d) ℂ := slot i raisingMatrix₂

lemma raisingAxis_blocks (i : Fin d) :
    (raisingAxis i).submatrix (edgeEndpointEquiv i) (edgeEndpointEquiv i) = blockDiagonal' (fun _ : Edge i => raisingMatrix₂) :=
  slot_blocks i raisingMatrix₂

lemma trace_raisingAxis (i : Fin d) : (raisingAxis i).trace = 0 := by
  have hz (k : Fin 2) : raisingMatrix₂ k k = 0 := by fin_cases k <;> rfl
  apply sum_eq_zero
  intro v _
  rw [diag_apply, raisingAxis, slot_apply', hz, zero_mul]

/-- The action of an invertible two-coordinate matrix in one tensor slot. -/
def slotGL (i : Fin d) : Mˣ →* (Matrix (Vertex d) (Vertex d) ℂ)ˣ :=
  Units.map { toFun := slot i, map_one' := slot_one i, map_mul' := slot_mul i }

lemma val_slotGL (i : Fin d) (g : Mˣ) : (slotGL i g).val = slot i g.val := rfl

lemma continuous_slotGL (i : Fin d) : Continuous (slotGL i) :=
  Units.continuous_map (slot (R := ℂ) (ι := Fin 2) i).continuous_of_finiteDimensional

lemma commute_slotGL {i j : Fin d} (h : i ≠ j) (g g' : Mˣ) :
    Commute (slotGL i g) (slotGL j g') :=
  Units.ext (slot_comm h g.val g'.val)

lemma slotGL_boost (i : Fin d) (δ : ℝ) (ζ : Circle) :
    slotGL i (boost δ ζ) = circularExponential (raisingAxis i) δ ζ := by
  apply Units.ext
  have h : Function.Injective (fun B : Matrix (Vertex d) (Vertex d) ℂ =>
      B.submatrix (edgeEndpointEquiv i) (edgeEndpointEquiv i)) :=
    (reindex (edgeEndpointEquiv i).symm (edgeEndpointEquiv i).symm).injective
  apply h
  dsimp only
  rw [val_slotGL, slot_blocks, ← circularExponential_submatrix, raisingAxis_blocks, circularExponential_blockDiagonal]
  rfl

end BooleanCube

end OAI.NumberTheory.Transcendence.IteratedPeriods
