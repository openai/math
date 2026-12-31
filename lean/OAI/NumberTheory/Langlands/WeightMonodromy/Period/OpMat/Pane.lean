module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.OpMat
public import OAI.NumberTheory.Langlands.BoxBook
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Scaled

/-!
# Row-band projectors

Each output-side projector in calibration (except perhaps one needed
only for the `power` test) is made of panes, i.e. rectangles on the
vectorized axes: certain rows, projecting at each entry to the suffix or
prefix digits or retaining altogether.

These projectors are plain, so usable for projecting out; they commute; and
they have an exact mass formula (#rows times #columns times mass in one
cell). This file gives notation and the elementary algebra and mass.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.OpMat

variable {d : ℕ} {R : Type*} [Ring R]

/-- A band of rows, each cell projected to `u` (typically either 1 or a
suffix projection). -/
def pane (s : Finset (Fin d)) (u : R) : Matrix (Axis d) (Axis d) R :=
  Matrix.diagonal (fun ij => if ij.2 ∈ s then u else 0)

variable (s t : Finset (Fin d)) (u v : R)

lemma pane_apply (i j) :
    pane s u i j = if i = j ∧ i.2 ∈ s then u else 0 := by
  simp [pane, Matrix.diagonal_apply, ← ite_and]

set_option backward.isDefEq.respectTransparency.types false in
lemma pane_one : pane s (1 : R) = onRow (proj s) := by
  ext ⟨_, _⟩ ⟨_, _⟩
  simp [pane_apply, onRow_apply, proj, Matrix.diagonal_apply, ← ite_and, and_assoc]

lemma pane_univ : pane (d := d) Finset.univ u = sc _ u := by
  ext
  simp [pane_apply, sc_apply]

lemma pane_empty : pane (d := d) ∅ u = 0 := by
  ext
  simp [pane_apply]

lemma pane_zero : pane s (0 : R) = 0 := by
  ext
  simp [pane_apply]

lemma pane_mul : pane s u * pane t v = pane (s ∩ t) (u * v) := by
  rw [pane, pane, pane, Matrix.diagonal_mul_diagonal]
  simp [ite_mul, mul_ite, ← ite_and, and_comm]

lemma pane_add : pane s u + pane s v = pane s (u+v) := by
  ext
  simp [pane_apply, ite_add_ite]

lemma pane_map {S : Type*} [Ring S] (f : R →+* S) :
    (pane s u).map f = pane s (f u) := by
  ext
  simp [pane_apply, apply_ite f]

/-- Axes on a given row set. -/
abbrev OnPane (s : Finset (Fin d)) := {i : Axis d // i.2 ∈ s}

def paneAxes (s : Finset (Fin d)) : OnPane s ↪ Axis d :=
  ⟨Subtype.val, Subtype.val_injective⟩

set_option backward.isDefEq.respectTransparency.types false in
open PageMatrix in
lemma pane_box :
    box (paneAxes s) (sc _ u) = pane s u := by
  rw [box_eq, Matrix.mul_assoc]
  ext i j
  rw [Matrix.mul_apply]
  simp only [sc_mul_apply, inc, prj, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, pane_apply]
  by_cases hi : i.2 ∈ s
  · rw [Finset.sum_eq_single_of_mem (⟨i, hi⟩ : OnPane s) (Finset.mem_univ _)]
    · simp [paneAxes, hi]
    · intro k _ hk
      have hne : i ≠ paneAxes s k := fun h => hk (Subtype.ext h.symm)
      rw [ite_eq_right hne, zero_mul]
  · rw [ite_eq_right (fun h => hi h.2)]
    apply Finset.sum_eq_zero
    intro k _
    have hne : i ≠ paneAxes s k := fun h => hi (h ▸ k.2)
    rw [ite_eq_right hne, zero_mul]

lemma pane_mul_sc : pane s u * sc _ v = pane s (u*v) := by
  rw [← pane_univ, pane_mul, Finset.inter_univ]

lemma sc_mul_pane : sc _ u * pane s v = pane s (u*v) := by
  rw [← pane_univ, pane_mul, Finset.univ_inter]

lemma pane_eq : pane s u = sc _ u * onRow (proj s) := by
  rw [← pane_one, sc_mul_pane, mul_one]

lemma pane_eq' : pane s u = onRow (proj s) * sc _ u := by
  rw [← pane_one, pane_mul_sc, one_mul]

variable {u v}

lemma pane_commute (h : Commute u v) : Commute (pane s u) (pane t v) := by
  unfold Commute SemiconjBy
  rw [pane_mul, pane_mul, Finset.inter_comm, h.eq]

lemma pane_idem (h : IsIdempotentElem u) : IsIdempotentElem (pane s u) := by
  unfold IsIdempotentElem
  rw [pane_mul, h.eq, Finset.inter_self]

lemma pane_orth (h : OrthIdem u v) : OrthIdem (pane s u) (pane t v) := by
  refine ⟨pane_idem _ h.left, pane_idem _ h.right, ?_, ?_⟩
  · rw [pane_mul, h.mul, pane_zero]
  · rw [pane_mul, h.rev, pane_zero]

variable {s t}

lemma pane_disjoint (h : Disjoint s t) (hu : IsIdempotentElem u)
    (hv : IsIdempotentElem v) : OrthIdem (pane s u) (pane t v) := by
  refine ⟨pane_idem _ hu, pane_idem _ hv, ?_, ?_⟩
  · rw [pane_mul, Finset.disjoint_iff_inter_eq_empty.mp h, pane_empty]
  · rw [pane_mul, Finset.disjoint_iff_inter_eq_empty.mp h.symm, pane_empty]

lemma pane_sub (h : s ⊆ t) (huv : SubIdem u v) :
    SubIdem (pane s u) (pane t v) := by
  refine ⟨pane_idem _ huv.left, pane_idem _ huv.right, ?_, ?_⟩
  · rw [pane_mul, huv.mul, Finset.inter_eq_left.mpr h]
  · rw [pane_mul, huv.rev, Finset.inter_eq_right.mpr h]

variable {I S : Type*} [Fintype I] [DecidableEq I]
  [MetricSpace S] [Zero S] (P : SplitBook (Matrix I I R) S)

lemma rk_pane (a : Axis d ↪ I) (s : Finset (Fin d)) (hu : IsIdempotentElem u)
    {m : ℝ} (h : ∀ i, P.rk (Matrix.single i i u) = m) :
    P.rk (PageMatrix.box a (pane s u)) = s.card * d * m := by
  have h0 (i : I) : P.rk (Matrix.single i i 0) = 0 := by
    rw [Matrix.single_zero, P.rk_zero]
  rw [pane, P.rk_box_diagonal]
  · simp only [apply_ite (Matrix.single _ _), apply_ite P.rk, h, h0]
    simp [Fintype.sum_prod_type]
    ring
  · intro i
    split
    · exact hu
    · exact .zero

/-!
## Effect on columns

Suppose the coefficient image respects prefix, i.e. if `u` is
projection onto suffix, multiplication carries `1-u` to `1-u`.
Then at suffix outputs we need only the suffix of an input. Conversely,
if an input is entirely prefix, then so is the output.
-/

lemma pane_flat (t : Finset (Fin d)) (u : R) (M : BoxMat d R) :
    pane t u * flat M = sc _ u * flat (proj t * M) := by
  rw [flat_mul, pane_eq, Matrix.mul_assoc]

variable {A : Type*} [Ring A] (f : A →+* R)

lemma pane_flat_map (t : Finset (Fin d)) (u : R) (M : BoxMat d A) :
    pane t u * flat (f.mapMatrix M) = sc _ u * flat (f.mapMatrix (proj t * M)) := by
  rw [map_mul, mapMatrix_proj, pane_flat]

variable (hp : ∀ r, u * f r * u = u * f r)
include hp

lemma suffix_flat (M : BoxMat d A) :
    sc (Axis d) u * flat (f.mapMatrix M) * knob u = sc (Axis d) u * flat (f.mapMatrix M) := by
  ext i j
  rw [mul_sc_apply, sc_mul_apply, flat_apply]
  exact hp _

lemma suffix_pane_flat (t : Finset (Fin d)) (M : BoxMat d A) :
    pane t u * flat (f.mapMatrix M) * knob u = pane t u * flat (f.mapMatrix M) := by
  rw [pane_flat_map, suffix_flat f hp]

lemma prefix_flat (M : BoxMat d A) :
    sc _ (1-u) * flat (f.mapMatrix M) * knob (1-u) =
    flat (f.mapMatrix M) * knob (1-u) := by
  rw [map_sub, map_one, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul]
  apply sub_eq_self.mpr
  rw [map_sub, map_one, Matrix.mul_sub, Matrix.mul_one, suffix_flat f hp, sub_self]

lemma prefix_pane_flat (t : Finset (Fin d)) (M : BoxMat d A) :
    pane t (1-u) * flat (f.mapMatrix M) * knob (1-u) =
    flat (f.mapMatrix (proj t * M)) * knob (1-u) := by
  rw [pane_flat_map, prefix_flat f hp]

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.OpMat
