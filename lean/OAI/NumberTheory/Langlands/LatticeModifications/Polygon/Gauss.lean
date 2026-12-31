module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicTest

/-!
# Global Gauss chart for polygon return

Travel through the word by the cumulative product of the inputs
(no diagonal). Attach to each edge the cumulative frame K on
the right, regardless of the polygon orientation. In traveling
bases the normalized arrows for either orientation (at z=0)
are projections 1−uv. Here u is K restricted to some columns
and v is its inverse restricted to the corresponding rows.
Thus vᵢuᵢ=1. Total number of columns of the uᵢ is n.

We get a short list of cutting equations vᵢuⱼ=0 (i>j).
They globally cut out the polygon test ideal on matrix space!
Moreover on their zero locus the blocks of columns jointly
give an invertible matrix.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Polygon

open Matrix

variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S]
  {w : List (Step n E)} (b : Polygon w)

def Cut (i : b.Edge) (j : Fin n) : Prop :=
  (b.step i).factor = b.factor ∧ (b.step i).High b.factor j

instance (i : b.Edge) (j : Fin n) : Decidable (b.Cut i j) := Classical.propDecidable _

abbrev Slice (i : b.Edge) := {j // b.Cut i j}

abbrev Columns := Σ i, b.Slice i

abbrev Cells := Σ j : b.Edge, Σ i : {i // j < i}, b.Slice i.val × b.Slice j

lemma card_slice (i : b.Edge) : Fintype.card (b.Slice i) = b.wt i := by
  by_cases he : (b.step i).factor = b.factor
  swap
  · rw [b.wt_other he]
    have : IsEmpty (b.Slice i) := ⟨fun j => he j.property.1⟩
    exact Fintype.card_eq_zero

  let r := (b.step i).rank
  let e : {j : Fin n // j.val < r} ≃ Fin r :=
    { toFun := fun j => ⟨j.val.val, j.property⟩
      invFun := fun j => ⟨j.castLE (b.step i).rank_le, j.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  cases d : (b.step i).down
  · let f : b.Slice i ≃ {j : Fin n // ¬ j.val < r} :=
      .subtypeEquivRight (fun j => by simp only [Cut, Step.High, d, he, r]; simp)
    rw [b.wt_up he d, Fintype.card_congr f, Fintype.card_subtype_compl, Fintype.card_congr e,
      Fintype.card_fin, Fintype.card_fin]
  · let f : b.Slice i ≃ {j : Fin n // j.val < r} :=
      .subtypeEquivRight (fun j => by simp only [Cut, Step.High, d, he, r]; simp)
    rw [b.wt_down he d, Fintype.card_congr f, Fintype.card_congr e, Fintype.card_fin]

lemma card_columns : Fintype.card b.Columns = ∑ i, b.wt i := by
  simp only [Columns, Fintype.card_sigma, card_slice]

lemma after_weight (v : b.Vertex) :
    (∑ i : {i : b.Edge // v ≤ i.castSucc}, b.wt i.val) = FlagShape.rem b.wt v := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun i : b.Edge => v ≤ i.castSucc) (by simp)]
  induction v using Fin.reverseInduction with
  | last => simp
  | cast i ih =>
    rw [FlagShape.rem_succ, ← ih]
    rw [← Finset.sum_insert]
    congr 1
    · ext; simp; rw [le_iff_eq_or_lt, eq_comm]
    · simp

lemma card_cells : Fintype.card b.Cells = FlagShape.dim b.wt := by
  simp only [Cells, Fintype.card_sigma, Fintype.card_prod, card_slice]
  unfold FlagShape.dim
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, mul_comm, ← b.after_weight]
  rfl

variable (R) in
def inc (i : b.Edge) : Matrix (Fin n) (b.Slice i) R :=
  .of fun j a => if j = a.val then 1 else 0

lemma dir (i : b.Edge) : (b.inc R i)ᵀ * b.inc R i = 1 := by
  ext j k
  simp [mul_apply, inc, one_apply]
  simp only [Subtype.val_inj, eq_comm]

lemma cut_zero (i : b.Edge) :
    (b.step i).cut b.factor (0 : R) = 1 - b.inc R i * (b.inc R i)ᵀ := by
  ext j k
  have hc : (b.step i).cut b.factor (0 : R) j k =
      if j = k ∧ ¬ b.Cut i j then 1 else 0 := by
    unfold Step.cut Cut
    split
    · rename_i he
      simp only [he, true_and, Step.shrink, diagonal_apply]
      by_cases hj : j = k
      · subst k; split_ifs <;> simp_all
      · simp [hj]
    · rename_i he
      simp only [he, false_and, not_false_eq_true, and_true, one_apply]
  rw [hc, Matrix.sub_apply, mul_apply, one_apply]
  simp only [inc, transpose_apply, of_apply, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_subtype (Finset.univ.filter (b.Cut i)) (by simp)
    (fun a => if j = a then (if k = a then (1:R) else 0) else 0), Finset.sum_ite_eq]
  by_cases hj : j = k
  · subst k; by_cases h : b.Cut i j <;> simp [h]
  · simp [hj, Ne.symm hj]

abbrev Frames (R : Type) [CommRing R] :=
  b.Edge → (Matrix (Fin n) (Fin n) R)ˣ

namespace Frames

variable {b} (k : b.Frames R) (i : b.Edge)

/-- Column slice. -/
def u : Matrix (Fin n) (b.Slice i) R := (k i).val * b.inc R i

/-- Dual row slice. -/
def v : Matrix (b.Slice i) (Fin n) R := (b.inc R i)ᵀ * ((k i)⁻¹).val

lemma vu : k.v i * k.u i = 1 := by
  rw [v, u, Matrix.mul_assoc, ← Matrix.mul_assoc ((k i)⁻¹).val, Units.inv_mul,
    Matrix.one_mul, dir]

/-- Joint column matrix. -/
def U : Matrix (Fin n) b.Columns R :=
  .of fun r a => k.u a.1 r a.2

/-- Global list of polygon cutters. -/
def cut (a : b.Cells) : R :=
  (k.v a.2.1.1 * k.u a.1) a.2.2.1 a.2.2.2

lemma cut_zero_iff : k.cut = 0 ↔ ∀ i j, j < i → k.v i * k.u j = 0 := by
  constructor
  · intro h i j l; ext a c; exact congrFun h ⟨j, ⟨i, l⟩, a, c⟩
  · intro h; funext ⟨j, ⟨i, l⟩, a, c⟩
    exact congrFun₂ (h i j l) a c

/-- Product of projections for this suffix. -/
def tail (r : b.Vertex) : Matrix (Fin n) (Fin n) R :=
  Fin.reverseInduction 1 (fun i t => (1 - k.u i * k.v i) * t) r

@[simp] lemma tail_last : k.tail (Fin.last _) = 1 := by simp [tail]

lemma tail_cast : k.tail i.castSucc = (1 - k.u i * k.v i) * k.tail i.succ := by
  simp [tail]

def d : Matrix (b.Slice i) (Fin n) R := k.v i * k.tail i.succ

def D : Matrix b.Columns (Fin n) R := .of fun a => k.d a.1 a.2

lemma tail_cast' : k.tail i.castSucc = k.tail i.succ - k.u i * k.d i := by
  rw [tail_cast, sub_mul, one_mul, Matrix.mul_assoc, d]

lemma UD : k.U * k.D = 1 - k.tail 0 := by
  have h : k.U * k.D = ∑ i : b.Edge, (k.tail i.succ - k.tail i.castSucc) := by
    simp_rw [tail_cast', sub_sub_cancel]
    ext r s; rw [mul_apply, Fintype.sum_sigma, Matrix.sum_apply]; rfl
  rw [h, Finset.sum_sub_distrib]
  have := (Fin.sum_univ_succ k.tail).symm.trans (Fin.sum_univ_castSucc k.tail)
  rw [tail_last] at this
  rw [sub_eq_sub_iff_add_eq_add, add_comm, this, add_comm]

lemma cut_of_DU (h : k.D * k.U = 1) : k.cut = 0 := by
  rw [cut_zero_iff]
  intro i j hi
  have hd (p : b.Edge) (hp : j < p) : k.d p * k.u j = 0 := by
    ext a c
    change (k.D * k.U) ⟨p, a⟩ ⟨j, c⟩ = 0
    rw [h, one_apply, ite_eq_right]
    exact fun h => hp.ne' (congrArg Sigma.fst h)
  have ht (r : b.Vertex) (hr : j.succ ≤ r) : k.tail r * k.u j = k.u j := by
    induction r using Fin.reverseInduction with
    | last => simp
    | cast p ih =>
      rw [tail_cast', Matrix.sub_mul, ih (hr.trans Fin.castSucc_lt_succ.le),
        Matrix.mul_assoc, hd p hr, Matrix.mul_zero, sub_zero]
  rw [← ht i.succ (Fin.succ_le_succ_iff.mpr hi.le), ← Matrix.mul_assoc]
  exact hd i hi

lemma DU_of_cut (h : k.cut = 0) : k.D * k.U = 1 := by
  rw [cut_zero_iff] at h
  ext ⟨i, a⟩ ⟨j, c⟩
  have ht (r : b.Vertex) :
      k.tail r * k.u j = if j.succ ≤ r then k.u j else 0 := by
    induction r using Fin.reverseInduction with
    | last => simp [Fin.le_last]
    | cast p ih =>
      rw [tail_cast, Matrix.mul_assoc, ih]
      simp only [Fin.succ_le_succ_iff, Fin.succ_le_castSucc_iff]
      rcases lt_trichotomy j p with l|rfl|l
      · simp [l, l.le, Matrix.sub_mul, Matrix.mul_assoc, h p j l]
      · simp [Matrix.sub_mul, Matrix.mul_assoc, vu]
      · rw [ite_eq_right (not_le.mpr l), ite_eq_right (not_lt.mpr l.le), Matrix.mul_zero]
  rw [one_apply]
  change (k.d i * k.u j) a c = _
  rw [d, Matrix.mul_assoc, ht]
  simp only [Fin.succ_le_succ_iff]
  rcases lt_trichotomy i j with l|rfl|l
  · rw [ite_eq_right (not_le.mpr l), ite_eq_right, Matrix.mul_zero, Matrix.zero_apply]
    exact fun h => l.ne (congrArg Sigma.fst h)
  · simp [vu, one_apply]
  · rw [ite_eq_left l.le, h i j l, Matrix.zero_apply, ite_eq_right]
    exact fun h => l.ne' (congrArg Sigma.fst h)

end Frames

def colEquiv (ht : ∑ i, b.wt i = n) : b.Columns ≃ Fin n :=
  Fintype.equivOfCardEq (by rw [b.card_columns, ht, Fintype.card_fin])

lemma Frames.cut_iff_tail (k : b.Frames R) (ht : ∑ i, b.wt i = n) :
    k.cut = 0 ↔ k.tail 0 = 0 := by
  rw [show k.cut = 0 ↔ k.D * k.U = 1 from ⟨k.DU_of_cut, k.cut_of_DU⟩,
    Matrix.mul_eq_one_comm_of_equiv (b.colEquiv ht), Frames.UD]
  exact sub_eq_self

variable (x : Input w R)

def Input.trail : Fin (w.length+1) → Gauge n E R :=
  Fin.partialProd x

lemma Input.trail_succ (i : Fin w.length) :
    x.trail i.succ = x.trail i.castSucc * x i := Fin.partialProd_succ ..

def frames : b.Frames R := fun i => x.trail (b.edge i).succ b.factor

lemma arrow_frames (i : b.Edge) :
    (x.trail (b.vertex i.castSucc) b.factor).val * b.arrow 0 x i =
      (1 - (b.frames x).u i * (b.frames x).v i) *
        (x.trail (b.vertex i.succ) b.factor).val := by
  let K := x.trail (b.edge i).succ b.factor
  have h : K.val * (b.step i).cut b.factor 0 =
      (1 - (b.frames x).u i * (b.frames x).v i) * K.val := by
    rw [cut_zero, mul_sub, mul_one, sub_mul, one_mul, Frames.u, Frames.v,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [show b.frames x i = K from rfl, Units.inv_mul, Matrix.mul_one]
  dsimp [K] at h
  simp only [vertex_castSucc, vertex_succ, arrow]
  split
  · rw [← h, Input.trail_succ, ← mul_assoc]; rfl
  · rw [← mul_assoc, h, mul_assoc, Input.trail_succ, Pi.mul_apply, Units.val_mul,
      mul_assoc, Units.mul_inv, mul_one]

lemma suf_frames (r : b.Vertex) :
    (x.trail (b.vertex r) b.factor).val * b.suf 0 x r =
      (b.frames x).tail r * (x.trail (b.vertex (Fin.last _)) b.factor).val := by
  induction r using Fin.reverseInduction with
  | last => simp
  | cast p ih =>
    rw [suf_cast, ← mul_assoc, arrow_frames, mul_assoc, ih, Frames.tail_cast, mul_assoc]

lemma cut_iff_test (ht : ∑ i, b.wt i = n) :
    (b.frames x).cut = 0 ↔ b.test 0 x = 0 := by
  rw [Frames.cut_iff_tail b _ ht, ← suf_zero]
  have h := b.suf_frames x 0
  constructor
  · intro he
    rw [he, zero_mul] at h
    exact (x.trail _ _).isUnit.mul_right_eq_zero.mp h
  · intro he
    rw [he, mul_zero] at h
    exact (x.trail _ _).isUnit.mul_left_eq_zero.mp h.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Polygon
