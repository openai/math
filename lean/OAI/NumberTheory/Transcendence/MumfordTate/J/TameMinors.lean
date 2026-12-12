module

public import OAI.NumberTheory.Transcendence.Arith.Local.CutEigen
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# A minors lemma

Given inertia equivariance for a matrix over the truncated valuation ring
and a sharp estimate for its determinant based on column valuations,
we read all eigenvalues of the inertia matrices, with multiplicity and
matched to columns.

We inductively drop a dimension while preserving the accuracy estimate.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Tame.Minors

open Matrix Polynomial Arith.Local Arith.Local.Cut

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem extend_column {K : Type} [Field K] {v : n → K} (hv : v ≠ 0) (j : n) :
    ∃ B : (Matrix n n K)ˣ, ∀ i, B.val i j = v i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  let A := (1 : Matrix n n K).updateCol i v
  have det : A.det = v i := by
    simpa [one_apply] using det_updateCol_sum (1 : Matrix n n K) i v
  let B := A.submatrix id (Equiv.swap j i)
  have hB : IsUnit B := (isUnit_iff_isUnit_det _).mpr (by
    rw [det_permute', det]
    exact (IsUnit.map (Int.castRingHom K) (Units.isUnit _)).mul (isUnit_iff_ne_zero.mpr hi))
  refine ⟨hB.unit, fun k => ?_⟩
  change A k (Equiv.swap j i j) = _
  rw [Equiv.swap_apply_left]
  exact updateCol_self ..

variable {d : ℕ}

section
variable {R : Type} [CommRing R] {A : Matrix (Fin (d + 1)) (Fin (d + 1)) R}

private def Upper (A : Matrix (Fin (d + 1)) (Fin (d + 1)) R) : Prop :=
  ∀ i : Fin d, A i.succ 0 = 0

private theorem Upper.det (h : Upper A) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp [h _]

private theorem Upper.charpoly (h : Upper A) :
    A.charpoly = (X - C (A 0 0)) * (A.submatrix Fin.succ Fin.succ).charpoly := by
  have h' : Upper A.charmatrix := fun i => by
    simp [h i]
  have sub : A.charmatrix.submatrix Fin.succ Fin.succ =
      (A.submatrix Fin.succ Fin.succ).charmatrix := by
    ext i j : 2
    simp [charmatrix_apply, diagonal_apply]
  rw [Matrix.charpoly, h'.det, charmatrix_apply_eq, sub]
  rfl

private theorem Upper.sub (h : Upper A) (Y : Matrix (Fin (d + 1)) (Fin (d + 1)) R)
    (f : Fin d → Fin (d + 1)) :
    (A * Y).submatrix Fin.succ f =
      A.submatrix Fin.succ Fin.succ * Y.submatrix Fin.succ f := by
  ext i j
  rw [submatrix_apply, mul_apply, Fin.sum_univ_succ, h, zero_mul, zero_add]
  rfl

private theorem Upper.sub_pow (h : Upper A) (m : ℕ) :
    (A ^ m).submatrix Fin.succ Fin.succ = A.submatrix Fin.succ Fin.succ ^ m := by
  induction m with
  | zero => ext; simp [one_apply]
  | succ m ih => rw [pow_succ', pow_succ', h.sub, ih]

private theorem upper_conj {v : Fin (d + 1) → R} {B : (Matrix (Fin (d + 1)) (Fin (d + 1)) R)ˣ}
    (hB : ∀ i, B.val i 0 = v i) (h : ∃ a : R, A *ᵥ v = a • v) :
    Upper (B⁻¹.val * A * B.val) := by
  obtain ⟨a, h⟩ := h
  let e : Fin (d + 1) → R := Pi.single 0 1
  have be : B.val *ᵥ e = v := by ext; simp [e, hB]
  have : (B⁻¹.val * A * B.val) *ᵥ e = a • e := by
    rw [← mulVec_mulVec, be, ← mulVec_mulVec, h, mulVec_smul, ← be, mulVec_mulVec,
        Units.inv_mul, one_mulVec]
  intro i
  simpa [e] using congrFun this i.succ

end

variable {p m L : ℕ} [hp : Fact p.Prime] {δ : ℝ}
local notation "k" => res (Qpbar p)
local notation "I" => inertia p

theorem val_det_ge {w : n → ℝ} {Y : Matrix n n (Cut p L)}
    (h : ∀ i j, w j ≤ (Y i j).val) :
    min (∑ j, w j) (L / (p : ℝ)) ≤ Y.det.val := by
  rw [det_apply']
  refine val_sum_ge (min_le_right ..)
    (fun σ _ => le_trans ?_ (le_val_mul_left ..))
  rw [val_prod]
  exact min_le_min (Finset.sum_le_sum (fun j _ => h (σ j) j)) le_rfl

structure Sharp (s : Good p L) (m : ℕ) (δ : ℝ) (w : n → ℝ)
    (Y : Matrix n n (Cut p L)) (M : I → Matrix n n k) : Prop where
  mpos : m ≠ 0
  col : ∀ i j, w j ≤ (Y i j).val
  det_le : Y.det.val ≤ (∑ j, w j) + δ
  margin : Y.det.val < ((L : ℝ) - 4) / p
  eqv : ∀ g : I, Y.map (act g) = (M g).map s.coeff * Y
  power : ∀ g, ∃ a : ℕ, (M g ^ m) ^ (p ^ a) = 1

def Assigned (m : ℕ) (δ : ℝ) (w : n → ℝ) (M : I → Matrix n n k) : Prop :=
  ∃ b : n → ℤ, (∀ j, |(b j : ℝ) / m - w j| ≤ δ) ∧
    ∀ g, (M g).charpoly = ∏ j, (X - C (fundamental p m g ^ b j).val)

namespace Sharp

variable {s : Good p L}

section
variable {w : n → ℝ} {Y : Matrix n n (Cut p L)} {M : inertia p → Matrix n n (res (Qpbar p))}
variable (h : Sharp s m δ w Y M)
include h

theorem lt : Y.det.val < L / (p : ℝ) :=
  h.margin.trans (div_lt_div_of_pos_right (sub_lt_self _ (by norm_num)) (p_pos p))

theorem det_ge : (∑ j, w j) ≤ Y.det.val :=
  (min_le_iff.mp (val_det_ge h.col)).resolve_right h.lt.not_ge

theorem det_eigen :
    ∃ b : ℤ, (b : ℝ) / m = Y.det.val ∧ ∀ g, (M g).det = (fundamental p m g ^ b).val := by
  obtain ⟨b, hb, χ⟩ := s.eigen h.margin h.mpos (χ := fun g => (M g).det) (fun g => by
    obtain ⟨a, ha⟩ := h.power g
    apply (iterateFrobenius k p a).injective
    rw [map_one, iterateFrobenius_def, ← det_pow, ← det_pow, ha, det_one]) (fun g => by
    rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, h.eqv, det_mul]
    rfl)
  exact ⟨b, by rw [hb, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr h.mpos)], χ⟩

theorem simultaneous [Nonempty n] :
    ∃ v : n → k, v ≠ 0 ∧ ∀ g, ∃ a : k, M g *ᵥ v = a • v := by
  obtain ⟨⟨i, j⟩, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun u : n × n => (Y u.1 u.2).val) Finset.univ_nonempty
  let y := Y i j
  have dvd (a b) : y ∣ Y a b := dvd_of_val_le (hmin (a, b) (Finset.mem_univ _))
  have hy : y ≠ 0 := by
    intro e
    have : Y = 0 := Matrix.ext fun a b => zero_dvd_iff.mp (e ▸ dvd a b)
    exact (val_lt_top.mp h.lt) (by rw [this, det_zero])
  choose z hz using (fun a => dvd a j)
  refine ⟨fun a => s.red (z a), ?_, fun g => ?_⟩
  · have hi : s.red (z i) = 1 :=
      (s.red_cancel hy (show y * z i = y * 1 from (hz i).symm.trans (mul_one y).symm)).trans
        (map_one _)
    exact fun e => zero_ne_one ((congrFun e i).symm.trans hi)
  obtain ⟨u, hu⟩ := dvd_of_val_le (val_act g.val y).ge

  refine ⟨s.red u, funext fun a => ?_⟩
  have eq : y * (∑ b, s.coeff (M g a b) * z b) = y * (u * act g (z a)) := by
    rw [← mul_assoc, ← hu, ← map_mul, ← hz, Finset.mul_sum]
    change _ = Y.map (act g) a j
    rw [h.eqv, mul_apply]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [mul_left_comm, ← hz]
    rfl
  have := s.red_cancel hy eq
  simp only [map_sum, map_mul, s.red_coeff, s.red_act] at this
  exact this

theorem change (B : (Matrix n n k)ˣ) :
    Sharp s m δ w (B.val.map s.coeff * Y) (fun g => B.val * M g * B⁻¹.val) := by
  have unit : IsUnit (B.val.map s.coeff).det :=
    (isUnit_iff_isUnit_det _).mp (B.isUnit.map s.coeff.mapMatrix)
  refine ⟨h.mpos, ?_, by rw [det_mul, val_mul_of_isUnit unit]; exact h.det_le,
    by rw [det_mul, val_mul_of_isUnit unit]; exact h.margin, ?_, ?_⟩
  · intro i j
    rw [mul_apply]
    exact val_sum_ge ((h.col i j).trans (val_le _)) (fun _ _ =>
      (h.col _ j).trans (le_val_mul_left _ _))
  · intro g
    have fixed : (B.val.map s.coeff).map (act g) = B.val.map s.coeff :=
      Matrix.ext (fun i j => s.act_coeff g (B.val i j))
    rw [Matrix.map_mul, fixed, h.eqv, ← mul_assoc, ← mul_assoc,
        ← Matrix.map_mul, ← Matrix.map_mul, mul_assoc _ B⁻¹.val, Units.inv_mul, mul_one]
  · intro g
    obtain ⟨a, ha⟩ := h.power g
    exact ⟨a, by rw [Units.conj_pow, Units.conj_pow, ha, mul_one, Units.mul_inv]⟩

end

section
variable {w : Fin (d + 1) → ℝ} {Y : Matrix (Fin (d + 1)) (Fin (d + 1)) (Cut p L)}
variable {M : inertia p → Matrix (Fin (d + 1)) (Fin (d + 1)) (res (Qpbar p))}
variable (h : Sharp s m δ w Y M)
include h

-- A submatrix with the same accuracy, by Laplace expansion.
private theorem column :
    ∃ j : Fin (d + 1), (Y 0 j).val +
      (Y.submatrix Fin.succ j.succAbove).det.val ≤ Y.det.val := by
  let term := fun j : Fin (d + 1) =>
    (-1) ^ (j : ℕ) * Y 0 j * (Y.submatrix Fin.succ j.succAbove).det
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
    (fun j => (term j).val) Finset.univ_nonempty
  have bound : (term j).val ≤ Y.det.val := by
    rw [det_succ_row_zero]
    exact val_sum_ge (val_le _) hj
  dsimp only [term] at bound
  rw [mul_assoc] at bound
  have := (le_val_mul_left ..).trans bound
  rw [val_mul] at this
  exact ⟨j, (min_le_iff.mp this).resolve_right h.lt.not_ge⟩

private theorem drop (hu : ∀ g, Upper (M g)) :
    ∃ j : Fin (d + 1),
      Sharp s m δ (w ∘ j.succAbove) (Y.submatrix Fin.succ j.succAbove)
        (fun g => (M g).submatrix Fin.succ Fin.succ) := by
  obtain ⟨j, hj⟩ := h.column
  refine ⟨j, h.mpos, fun _ _ => h.col _ _, ?_, ?_, ?_, ?_⟩
  · have bound := hj.trans h.det_le
    rw [Fin.sum_univ_succAbove _ j, add_assoc] at bound
    exact le_of_add_le_add_left
      ((add_le_add (h.col 0 j) le_rfl).trans bound)
  · exact ((le_add_of_nonneg_left (val_nonneg _)).trans hj).trans_lt h.margin
  · intro g
    change (Y.map (act g)).submatrix _ _ = _
    have u : Upper ((M g).map s.coeff) := fun i => by rw [map_apply, hu, map_zero]
    rw [h.eqv, u.sub]
    rfl
  · intro g
    obtain ⟨a, ha⟩ := h.power g
    exact ⟨a, by rw [← pow_mul, ← (hu g).sub_pow, pow_mul, ha,
      submatrix_one _ (Fin.succ_injective _)]⟩

end

private theorem assign_fin {w : Fin d → ℝ} {Y M}
    (h : Sharp s m δ w Y M) :
    Assigned m δ w M := by
  induction d with
  | zero =>
    exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun g => by simp⟩
  | succ d ih =>
    -- By a basis change assume the first line is stable.
    suffices step : ∀ {Y' M'}, Sharp s m δ w Y' M' → (∀ g, Upper (M' g)) →
        Assigned m δ w M' by
      obtain ⟨v, hv, e⟩ := h.simultaneous
      obtain ⟨B, hB⟩ := extend_column hv 0
      obtain ⟨b, hb, poly⟩ := step (h.change B⁻¹) (fun g => by
        rw [inv_inv]; exact upper_conj hB (e g))
      refine ⟨b, hb, fun g => ?_⟩
      rw [← poly g]
      rw [coe_units_inv B⁻¹, charpoly_units_conj]
    clear h Y M
    intro Y M h hu
    obtain ⟨j, h'⟩ := h.drop hu
    obtain ⟨b, hb, poly⟩ := ih h'
    -- The missing character is read as a ratio of determinants.
    obtain ⟨t, ht, det⟩ := h.det_eigen
    obtain ⟨t', ht', det'⟩ := h'.det_eigen
    refine ⟨Fin.insertNth j (t - t') b, ?_, ?_⟩
    · intro i
      induction i using Fin.succAboveCases j
      · rw [Fin.insertNth_apply_same, Int.cast_sub, sub_div, ht, ht']
        have l := h.det_ge
        have u := h.det_le
        rw [Fin.sum_univ_succAbove _ j] at l u
        have l' := h'.det_ge
        have u' := h'.det_le
        simp only [Function.comp_apply] at l' u'
        exact abs_le.mpr ⟨by linarith only [l, u'], by linarith only [l', u]⟩
      · rename_i i
        rw [Fin.insertNth_apply_succAbove]
        exact hb i
    · intro g
      have diag : M g 0 0 = (fundamental p m g ^ (t - t')).val := by
        apply mul_right_cancel₀ (fundamental p m g ^ t').ne_zero
        rw [← Units.val_mul, ← zpow_add, sub_add_cancel, ← det, ← det', (hu g).det]
      rw [(hu g).charpoly, diag, Fin.prod_univ_succAbove _ j]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      rw [poly]

theorem assigned {w : n → ℝ} {Y M} (h : Sharp s m δ w Y M) :
    Assigned m δ w M := by
  let e := Fintype.equivFin n
  have h' : Sharp s m δ (fun i => w (e.symm i)) (reindex e e Y)
      (fun g => reindex e e (M g)) := by
    refine ⟨h.mpos, fun _ _ => h.col _ _, ?_, ?_, ?_, ?_⟩
    · rw [det_reindex_self, e.symm.sum_comp]
      exact h.det_le
    · rw [det_reindex_self]
      exact h.margin
    · intro g
      change reindexRingEquiv _ e (Y.map (act g)) = _
      rw [h.eqv, map_mul]
      rfl
    · intro g
      obtain ⟨a, ha⟩ := h.power g
      refine ⟨a, ?_⟩
      change (reindexRingEquiv _ e (M g) ^ m) ^ _ = _
      rw [← map_pow, ← map_pow, ha, map_one]
  obtain ⟨b, hb, poly⟩ := assign_fin h'
  refine ⟨b ∘ e, fun i => by simpa using hb (e i), fun g => ?_⟩
  rw [← charpoly_reindex e, poly g, ← e.prod_comp]
  rfl

end Sharp
end OAI.NumberTheory.Transcendence.MumfordTate.J.Tame.Minors
