module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.DeepKit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Circle

/-!
# Phase shift error

Integer packing compares a low hiding translation with a high reading.
This file estimates the resulting row shift by a displacement phase,
allowing a coarse pre-reading. The bound is valid on all inputs except
possibly y near an edge (`card_outer_le`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open ZMod

variable {r n N : ℕ} [NeZero n] [NeZero N]

/-- Away from wraps. -/
def Interior (δ : ℝ) (y : Fin r → ZMod n) : Prop :=
  ∀ j, δ < ‖toAddCircle (y j)‖

lemma card_outer_le {δ : ℝ} (h : 0 ≤ δ) :
    Nat.card {y : Fin r → ZMod n // ¬ Interior δ y} ≤
      (r:ℝ) * (2 * δ + 3 / n) * Nat.card (Fin r → ZMod n) := by
  classical
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  let c := ⌈δ * n⌉
  have hc : 0 ≤ c := Int.ceil_nonneg (mul_nonneg h hn.le)
  let s := Finset.Icc (-c) c
  let Y := Fin r → ZMod n
  let Edge := {y : Y // ¬ Interior δ y}
  have (y : Edge) : ∃ j : Fin r, ∃ a : s, y.val j = (a.val : ZMod n) := by
    obtain ⟨j, hj⟩ := not_forall.mp y.property
    obtain ⟨a, ha, haz⟩ := small_code (y.val j) c ((not_lt.mp hj).trans
      ((le_div_iff₀ hn).mpr (Int.le_ceil _)))
    exact ⟨j, ⟨a, Finset.mem_Icc.mpr (abs_le.mp ha)⟩, haz⟩
  choose j a ha using this
  have hcard : Nat.card (Edge × ZMod n) ≤ Nat.card ((Fin r × s) × Y) := by
    let enc (w : Edge × ZMod n) := ((j w.1, a w.1), Function.update w.1.val (j w.1) w.2)
    let dec (w : (Fin r × s) × Y) : Y × ZMod n :=
      (Function.update w.2 w.1.1 (w.1.2.val : ZMod n), w.2 w.1.1)
    have idd (w) : dec (enc w) = (w.1.val, w.2) := by
      simp [dec, enc, ←ha]
    apply Nat.card_le_card_of_injective enc
    intro x y hxy
    have e := congrArg dec hxy
    rw [idd, idd, Prod.mk.injEq] at e
    exact Prod.ext (Subtype.ext e.1) e.2
  simp only [Nat.card_prod, Nat.card_fin] at hcard
  rw [show Nat.card (ZMod n) = n by rw [Nat.card_eq_fintype_card, ZMod.card]] at hcard
  rw [← mul_le_mul_iff_left₀ hn]
  calc
    _ ≤ (r:ℝ) * Nat.card s * Nat.card Y := by exact_mod_cast hcard
    _ ≤ (r:ℝ) * ((2 * δ + 3 / n) * n) * Nat.card Y := by
      gcongr
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      have : (s.card:ℝ) = c + 1 - -c := by
        exact_mod_cast Int.card_Icc_of_le (-c) c (by omega)
      rw [this, add_mul, div_mul_cancel₀ _ hn.ne']
      linarith [Int.ceil_lt_add_one (δ * n)]
    _ = _ := by unfold Y; ring

lemma atPoint_mem (y : Fin r → ZMod n) (j : Fin r) : atPoint y j ∈ Set.Ico (0:ℝ) 1 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le,
    (div_lt_one hn).mpr (by exact_mod_cast val_lt _)⟩

lemma Interior.bounds {δ : ℝ} {y : Fin r → ZMod n} (h : Interior δ y) (j : Fin r) :
    δ < atPoint y j ∧ atPoint y j < 1 - δ := by
  have hj := h j
  rw [toAddCircle_apply] at hj
  change δ < ‖(↑(atPoint y j) : UnitAddCircle)‖ at hj
  obtain ⟨h0, h1⟩ := atPoint_mem y j
  have h0' := dist_view (atPoint y j) 0
  have h1' := dist_view 1 (atPoint y j)
  rw [AddCircle.coe_zero, dist_zero_right, sub_zero, abs_of_nonneg h0] at h0'
  rw [AddCircle.coe_period, dist_zero_left, abs_of_nonneg (by linarith)] at h1'
  exact ⟨hj.trans_le h0', by linarith⟩

lemma Interior.err {δ : ℝ} {y : Fin r → ZMod n} (h : Interior δ y) (j : Fin r)
    (v : Fin r → ℝ) (u : ℝ) (hu : |v j * u| + 1 / n ≤ δ) :
    |atPoint (y + col n v u) j - atPoint y j - v j * u| ≤ 1 / n := by
  let s : ℝ := ⌊(n:ℝ) * (v j * u)⌋ / n
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hs : |s - v j * u| ≤ 1 / n := by
    unfold s
    rw [div_sub' hn.ne', abs_div, abs_of_pos hn]
    gcongr
    apply abs_le.mpr
    constructor <;> linarith [Int.lt_floor_add_one ((n:ℝ) * (v j * u)),
      Int.floor_le ((n:ℝ) * (v j * u))]
  have hy := h.bounds j
  have hm : atPoint y j + s ∈ Set.Ico (0:ℝ) 1 := by
    have hs' := abs_le.mp hs
    constructor <;> linarith [neg_abs_le (v j * u), le_abs_self (v j * u)]
  have hx := atPoint_mem (y + col n v u) j
  rw [← zero_add (1:ℝ)] at hx hm
  have eq : atPoint (y + col n v u) j = atPoint y j + s := by
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico hx hm).mp
    unfold atPoint s col
    rw [AddCircle.coe_add, ←toAddCircle_intCast, ←toAddCircle_apply,
      ←toAddCircle_apply, ←map_add]
    rfl
  rwa [eq, add_sub_cancel_left]

lemma col_dot_err {δ : ℝ} {y : Fin r → ZMod n} (h : Interior δ y)
    (w v coarse : Fin r → ℝ) (u C E : ℝ) (hu : ∀ j, |v j * u| + 1 / n ≤ δ)
    (hw : ∀ j, |w j| ≤ C) (hc : ∀ j, |coarse j - atPoint y j| ≤ E) :
    |w ⬝ᵥ atPoint (y + col n v u) - w ⬝ᵥ coarse - w ⬝ᵥ v * u| ≤
      r * (C * (1 / n + E)) := by
  unfold dotProduct
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  conv_rhs => rw [← Fintype.card_fin r, ← Finset.card_univ, ← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro j _
  rw [mul_assoc, ← mul_sub, ← mul_sub, abs_mul]
  apply mul_le_mul (hw j) _ (abs_nonneg _) ((abs_nonneg _).trans (hw j))
  obtain ⟨h1, h2⟩ := abs_le.mp (h.err j v u (hu j))
  obtain ⟨h3, h4⟩ := abs_le.mp (hc j)
  apply abs_le.mpr; constructor <;> linarith

lemma row_dist (w a : Fin r → ℝ) (θ o : ℝ) :
    dist (toAddCircle (row N w a θ o)) (↑(θ * (w ⬝ᵥ a) + o / N : ℝ)) ≤ 1 / N := by
  have h : row N w a θ o = cell N (↑(θ * (w ⬝ᵥ a) + o / N : ℝ)) := by
    rw [row, cell_coe, mul_add, mul_assoc, mul_div_cancel₀ _ (NeZero.ne (N:ℝ))]
  rw [h, dist_comm]
  exact dist_cell _

lemma phase_gate {δ : ℝ} {y : Fin r → ZMod n} (h : Interior δ y)
    (w v coarse : Fin r → ℝ) (u C E θ o target : ℝ) (φ : UnitAddCircle)
    (hu : ∀ j, |v j * u| + 1 / n ≤ δ)
    (hw : ∀ j, |w j| ≤ C) (hc : ∀ j, |coarse j - atPoint y j| ≤ E) :
    dist (toAddCircle (row N w (atPoint (y + col n v u)) θ o -
      row N w coarse θ o)) φ ≤
    2 / N + |θ| * (r * (C * (1 / n + E)) + |w ⬝ᵥ v - target| * |u|) +
      dist (↑(θ * (target * u) : ℝ)) φ := by
  rw [map_sub]
  refine (dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add ((dist_sub_sub_le ..).trans ((add_le_add
      (row_dist ..) (row_dist ..)).trans (by apply le_of_eq; ring))) ?_) le_rfl)
  rw [← AddCircle.coe_sub]
  apply (dist_view ..).trans
  rw [add_sub_add_right_eq_sub, ← mul_sub, ← mul_sub, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← abs_mul, sub_mul]
  exact (abs_sub_le ..).trans (add_le_add
    (col_dot_err h w v coarse u C E hu hw hc) le_rfl)

/-- Rounding discrepancy after adding a shift d approximating shift t. -/
lemma few_move (x t : UnitAddCircle) (d : ZMod N)
    (h : dist (toAddCircle d) t ≤ 8 / N) :
    ∃ a : ℤ, |a| ≤ 10 ∧ (cell N x + d) - cell N (x+t) = (a : ZMod N) := by
  apply small_code
  rw [map_sub, map_add, ← dist_eq_norm]
  refine (dist_triangle _ (x+t) _).trans ((add_le_add
    ((dist_add_add_le ..).trans (add_le_add (b := (1:ℝ) / N) ?_ h)) (dist_cell (x+t))).trans ?_)
  · rw [dist_comm]; exact dist_cell x
  · push_cast; apply le_of_eq; ring

lemma few_shear (x t : UnitAddCircle) :
    ∃ a : ℤ, |a| ≤ 10 ∧ cell N (x+t) - cell N x - cell N t = (a : ZMod N) := by
  obtain ⟨a, ha, e⟩ := few_move x t (cell N t) (by
    rw [dist_comm]
    refine (dist_cell _).trans ?_
    gcongr; norm_num)
  exact ⟨-a, by rwa [abs_neg], by rw [Int.cast_neg, ←e]; abel⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
