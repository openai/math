module
public import OAI.NumberTheory.ShaAV.MX.Dimension
public import OAI.NumberTheory.ShaAV.MX.Loc.Criteria
public import OAI.NumberTheory.ShaAV.MX.Loc.Rows
public import OAI.NumberTheory.ShaAV.SF.Jets.ArchKit

/-!
## Localization scales

Peak power is d² times the template multiplicity. Thus in the larger
degree, dimension is still only slightly bigger than the number of
slots (`dimension_bound`). Multiplying peak power by squared padding
buffer gives room to spare over the exponent cost (`mesh`).
-/

public section
noncomputable section
namespace SAV.MX.Loc

open Filter Module Real OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Jets

variable {X : AV} (A : DynData X) (l : ℕ)

private lemma power :
    ∀ᶠ j in atTop, exp (A.u.L ^ 4) ≤ ((4^l * A.t l j : ℕ) : ℝ) := by
  filter_upwards [(tendsto_natCast_atTop_atTop.comp (A.tendsto_t l)).eventually
    (eventually_ge_atTop (exp (A.u.L ^ 4)))] with j hj
  exact hj.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by positivity)))

private lemma four : 4^l = (2^l)^2 := pow_right_comm 2 2 l

variable [NNData] [NNTheory]

private lemma dim :
    ∀ᶠ j in atTop, ∀ ε : ℝ, A.defect l ≤ ε / 2 →
      (finrank ℂ (X.forms (4^l * A.J l j + 4^l * A.t l j)) : ℝ) ≤
        (1 + ε / 2) * Fintype.card (A.Slot l j) := by
  filter_upwards [A.dimension_bound l] with j hj ε h
  rw [← mul_add]
  exact (hj _ (Nat.mul_le_mul_left _ (by omega))).trans (by gcongr)

local notation "B" => A.u.Grid (2^l)

/-- Scale for torsion tests. -/
lemma stationary (he : (X.e : ℝ) ≤ A.u.L) :
    ∀ᶠ j in atTop, 2^l < A.u.D →
      Scale X (2*A.u.dim) (slotRows X.wt (A.N l j) B)
        A.u.L (4^l * A.J l j) (4^l * A.t l j) 1
        (1/2 / A.u.L^30) (j * A.u.L^3505) (A.u.L^2000 / (2^l : ℕ)) := by
  filter_upwards [eventually_ge_atTop 1, power A l, A.t_bounds l, dim A l,
    A.card_slot_bound l] with j hj hp ht hd hc hl
  exact {
    eps := by money only
    eps_le := by money only
    radius := by money only
    power := hp
    large := by money only [hj]
    mesh := by
      rw [four l, Nat.cast_mul]
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht.1 (Nat.cast_nonneg _)) (sq_nonneg _))
      rw [A.rate_coarse hl.ne]
      money only [hj, (A.T_coarse hl.ne).2]
    degree := fun i =>
      (Nat.cast_le.mpr (slotRows_degree X.wt_pos i)).trans
        (by money only [hj, he, A.N_le l j])
    card := hc.trans (exp_le_exp.mpr (by money only [hj]))
    room := by rw [Nat.cast_one, one_mul]; exact hd _ (by money only [A.defect_coarse hl.ne])
  }

attribute [local money_unfold] formalTauV

/-- Scale for axis probes. -/
lemma moving (he : (X.e : ℝ) ≤ A.u.L) :
    ∀ᶠ j in atTop, 2^l = A.u.D → ∀ k : ℕ, (k : ℝ) ≤ formalTauV A.u j →
      Scale X (2*A.u.dim) (probeRows X.wt (A.N l j) k B)
        A.u.L (4^l * A.J l j) (4^l * A.t l j) k
        (1/2 / A.u.P^(160 * Param.A)) (formalTauV A.u j * A.u.L^5)
        (1 / A.u.P^(2000 * Param.A)) := by
  filter_upwards [eventually_ge_atTop 1, power A l, A.t_bounds l, dim A l,
    A.card_slot_bound l] with j hj hp ht hd hc hl k hk
  exact {
    eps := by money only
    eps_le := by money only
    radius := by money only
    power := hp
    large := by money only [hj]
    mesh := by
      rw [four l, hl, Nat.cast_mul]
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht.1 (Nat.cast_nonneg _)) (sq_nonneg _))
      rw [A.rate_full hl]
      money only [hj, (A.T_full hl).2]
    degree := fun i =>
      (Nat.cast_le.mpr (probeRows_degree X.wt_pos i)).trans
        (by
          have h : (A.N l j : ℝ) ≤ j * A.u.L^3 := by money only [hj, he, A.N_le l j]
          money only [hj, hk, h])
    card := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      apply (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg k)).trans
      money only [hj,hk]
    room := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← mul_assoc]
      rw [mul_comm (k : ℝ)]
      exact mul_le_mul_of_nonneg_right (hd _ (by money only [A.defect_full hl])) (Nat.cast_nonneg _)
  }

end SAV.MX.Loc
