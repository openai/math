module

public import OAI.NumberTheory.Langlands.LatticeModifications.Width.API

/-!
# A grid average with a carry cost
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Width

open scoped BigOperators

variable {ι : Type} [Fintype ι]

/-- Refinement data. Mesh `τ` refined to `g`. `b` is our target error. -/
structure Refinement where
  τ : ℝ
  g : ℝ
  b : ℝ
  n : ℕ
  ht : 0 < τ
  hg : 0 < g
  hb : 0 < b
  eqn : τ = g * n

namespace Refinement

variable (r : Refinement)

lemma hn : 0 < r.n := by
  by_contra! h
  have := r.ht
  simp [r.eqn, Nat.eq_zero_of_le_zero h] at this

instance : NeZero r.n := ⟨r.hn.ne'⟩

def u (i : ι → Fin r.n) (k : ι) : ℝ := r.g * (i k).val

def period (j : ι → ℤ) (k : ι) : ℝ := r.τ * j k

lemma norm_u (i : ι → Fin r.n) : ‖r.u i‖ ≤ r.τ := by
  apply (pi_norm_le_iff_of_nonneg r.ht.le).mpr
  intro k
  have := r.hg
  rw [u, Real.norm_eq_abs, abs_of_nonneg (by positivity), r.eqn]
  gcongr
  exact (i k).isLt.le

lemma norm_period (j : ι → ℤ) : r.τ * ‖j‖ ≤ ‖r.period j‖ := by
  have := r.ht
  rw [←le_div_iff₀' r.ht]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  rw [le_div_iff₀' r.ht]
  simpa [period, Real.norm_eq_abs, abs_mul, abs_of_pos this, Int.norm_eq_abs] using
    norm_le_pi_norm (r.period j) k

open Classical in
def charge (j : ι → ℤ) : ℝ := if j = 0 then 0 else 1

def cost (x y : ι → ℝ) (j : ι → ℤ) : ℝ :=
  (r.b / r.g) * ‖x - (y + r.period j)‖ + charge j

def d (x y : ι → ℝ) : ℝ := ⨅ j, r.cost x y j

lemma charge_nonneg (j : ι → ℤ) : 0 ≤ charge j := by unfold charge; split <;> norm_num

lemma cost_nonneg (x y : ι → ℝ) (j) : 0 ≤ r.cost x y j :=
  add_nonneg (mul_nonneg (div_pos r.hb r.hg).le (norm_nonneg _)) (charge_nonneg j)

lemma d_nonneg (x y : ι → ℝ) : 0 ≤ r.d x y := le_ciInf (r.cost_nonneg x y)

lemma d_le (x y : ι → ℝ) (j) : r.d x y ≤ r.cost x y j :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr (r.cost_nonneg x y)⟩ j

lemma d_norm (x y : ι → ℝ) : r.d x y ≤ r.b/r.g * ‖x - y‖ := by
  have h : r.period (0 : ι → ℤ) = 0 := by ext; simp [period]
  simpa [cost, charge, h] using r.d_le x y 0

lemma d_self (x : ι → ℝ) : r.d x x = 0 :=
  le_antisymm (by simpa using r.d_norm x x) (r.d_nonneg ..)

lemma triangle (x y z : ι → ℝ) : r.d x z ≤ r.d x y + r.d y z := by
  rw [←sub_le_iff_le_add]
  apply le_ciInf
  intro j
  rw [sub_le_comm]
  apply le_ciInf
  intro k
  rw [sub_le_iff_le_add']
  apply (r.d_le x z (j+k)).trans
  unfold cost
  rw [add_add_add_comm _ (charge j), ←mul_add]
  have eq : x - (z + r.period (j+k)) =
      (x - (y + r.period j)) + (y - (z + r.period k)) := by
    ext
    simp only [Pi.sub_apply, Pi.add_apply, period, Int.cast_add]
    ring
  rw [eq]
  refine add_le_add (mul_le_mul_of_nonneg_left (norm_add_le ..) (div_pos r.hb r.hg).le) ?_
  unfold charge
  split_ifs with h a b <;> try norm_num
  simp_all

lemma approx (x y : ι → ℝ) : ∃ j, r.cost x y j < r.d x y + r.b :=
  exists_lt_of_ciInf_lt (lt_add_of_pos_right _ r.hb)

section
variable {n : ℕ}

private def mv (m : ℤ) (i : Fin n) : Fin n :=
  ⟨(((i.val : ℤ) + m) % n).toNat, by
    have hn : (0:ℤ) < n := by have := i.isLt; omega
    have := Int.emod_lt_of_pos ((i.val : ℤ)+m) hn
    omega⟩

private lemma mv_val (m : ℤ) (i : Fin n) :
    ((mv m i).val : ℤ) = ((i.val : ℤ)+m) % n :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := i.isLt; omega))

private lemma mv_neg (m : ℤ) (i : Fin n) : mv (-m) (mv m i) = i := by
  apply Fin.ext
  rw [←Int.ofNat_inj, mv_val, mv_val, Int.emod_add_emod, add_neg_cancel_right]
  exact Int.emod_eq_of_lt (by omega) (by omega)

private def shift (m : ι → ℤ) : Equiv.Perm (ι → Fin n) where
  toFun i k := mv (m k) (i k)
  invFun i k := mv (-m k) (i k)
  left_inv i := funext fun k => mv_neg (m k) (i k)
  right_inv i := funext fun k => by simpa using mv_neg (-m k) (i k)

private def carry (m : ι → ℤ) (i : ι → Fin n) (k : ι) : ℤ :=
  (((i k).val : ℤ)+m k) / n

omit [Fintype ι] in
private lemma carry_eq (m : ι → ℤ) (i : ι → Fin n) (k : ι) :
    (n : ℝ) * carry m i k =
      m k + ((i k).val - ((shift m i k).val : ℝ)) := by
  have e : (n : ℤ) * carry m i k = m k + ((i k).val - ((shift m i k).val : ℤ)) := by
    change _ = _ + (_ - ((mv _ _).val : ℤ))
    rw [mv_val, carry]
    have := Int.emod_add_mul_ediv (((i k).val : ℤ)+m k) n
    omega
  exact_mod_cast e

private lemma carry_mean [NeZero n] [DecidableEq ι] (m : ι → ℤ) (k : ι) :
    (n : ℝ) * (𝔼 i : ι → Fin n, |(carry m i k : ℝ)|) = |(m k : ℝ)| := by
  have eq : (n : ℝ) * (𝔼 i : ι → Fin n, (carry m i k : ℝ)) = m k := by
    simp only [Finset.mul_expect, carry_eq, Finset.expect_add_distrib, Fintype.expect_const,
      Finset.expect_sub_distrib]
    rw [Fintype.expect_equiv (shift m) (fun i => ((shift m i k).val : ℝ))
      (fun i => ((i k).val : ℝ)) (fun _ => rfl), sub_self, add_zero]
  rcases le_total 0 (m k) with h|h
  · have hp (i : ι → Fin n) : 0 ≤ (carry m i k : ℝ) :=
      by exact_mod_cast (Int.ediv_nonneg (by omega) (by omega) : 0 ≤ carry m i k)
    simpa only [abs_of_nonneg (hp _), abs_of_nonneg (by exact_mod_cast h : (0 : ℝ) ≤ m k)]
  have hn (i : ι → Fin n) : (carry m i k : ℝ) ≤ 0 := by
    have : carry m i k < 1 := by
      rw [carry, Int.ediv_lt_iff_lt_mul (by have := (i k).isLt; omega)]
      omega
    exact_mod_cast Int.le_of_lt_add_one this
  simp only [abs_of_nonpos (hn _), abs_of_nonpos (by exact_mod_cast h : (m k:ℝ) ≤ 0),
    Finset.expect_neg_distrib, mul_neg, eq]

end

lemma charge_le_one (j : ι → ℤ) : charge j ≤ 1 := by unfold charge; split <;> norm_num

lemma charge_le_sum (j : ι → ℤ) : charge j ≤ ∑ k, |(j k : ℝ)| := by
  unfold charge
  split
  · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  rename_i h
  obtain ⟨k,hk⟩ : ∃ k, j k ≠ 0 := by
    by_contra! hf
    exact h (funext hf)
  apply (Finset.single_le_sum (f := fun k => |(j k : ℝ)|)
    (fun i _ => by positivity) (Finset.mem_univ k)).trans'
  exact_mod_cast (by have := abs_pos.mpr hk; omega : 1 ≤ |j k|)

variable [DecidableEq ι]

private lemma carry_bound (m : ι → ℤ) {t : ℝ} (bound : ∀ k, r.g * |(m k : ℝ)| ≤ t) :
    (𝔼 i : ι → Fin r.n, charge (carry m i)) ≤ min 1 ((Fintype.card ι / r.τ) * t) := by
  refine le_min (Finset.expect_le Finset.univ_nonempty fun _ _ => charge_le_one _) ?_
  apply (Finset.expect_le_expect fun i _ => charge_le_sum _).trans
  rw [Finset.expect_sum_comm, div_mul_eq_mul_div, le_div_iff₀' r.ht, Finset.mul_sum]
  trans ∑ _ : ι, t
  · apply Finset.sum_le_sum
    intro k _
    rw [r.eqn, mul_assoc, carry_mean]
    exact bound k
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma approx_coord (a : ℝ) :
    ∃ j : ℤ, |a - r.g * j| ≤ r.g ∧ r.g * |(j : ℝ)| ≤ |a| := by
  have hg := r.hg
  let n := ⌊|a| / r.g⌋₊
  have h : r.g * n ≤ |a| := (le_div_iff₀' hg).mp (Nat.floor_le (by positivity))
  have h' : |a| < r.g * (n+1) := (div_lt_iff₀' hg).mp (Nat.lt_floor_add_one _)
  rcases le_total 0 a with hp|hp
  · rw [abs_of_nonneg hp] at h h' ⊢
    refine ⟨n, ?_, by simpa⟩
    rw [Int.cast_natCast, abs_le]
    constructor <;> linarith
  rw [abs_of_nonpos hp] at h h' ⊢
  refine ⟨-n, ?_, by simpa⟩
  rw [Int.cast_neg, Int.cast_natCast, abs_le]
  constructor <;> linarith

def avg (φ : (ι → ℝ) → ℝ) (x : ι → ℝ) := 𝔼 i, φ (r.u i + x)

/-- The averaged test is nearly Lipschitz, with bounded oscillation. -/
lemma near {φ : (ι → ℝ) → ℝ} (hφ : ∀ x y, φ x - φ y ≤ r.d x y) (x y : ι → ℝ) :
    r.avg φ x - r.avg φ y ≤ r.b + min 1 ((Fintype.card ι / r.τ) * ‖x-y‖) := by
  choose m hm bound using fun k => r.approx_coord (x k - y k)
  unfold avg
  rw [←Fintype.expect_equiv (shift m) (fun i => φ (r.u (shift m i) + y))
    (fun i => φ (r.u i + y)) (fun i => rfl), ←Finset.expect_sub_distrib]
  trans 𝔼 i : ι → Fin r.n, (r.b + charge (carry m i))
  · apply Finset.expect_le_expect
    intro i _
    apply ((hφ ..).trans (r.d_le _ _ (carry m i))).trans
    rw [cost]
    suffices ‖r.u i + x - (r.u (shift m i) + y + r.period (carry m i))‖ ≤ r.g by
      apply add_le_add_left
      exact (mul_le_mul_of_nonneg_left this (div_pos r.hb r.hg).le).trans
        (div_mul_cancel₀ _ r.hg.ne').le
    apply (pi_norm_le_iff_of_nonneg r.hg.le).mpr
    intro k
    simp only [Pi.sub_apply, Pi.add_apply, u, period, Real.norm_eq_abs]
    rw [r.eqn, mul_assoc, carry_eq]
    convert hm k using 2
    ring
  rw [Finset.expect_add_distrib, Fintype.expect_const]
  exact add_le_add_right (r.carry_bound m fun k => (bound k).trans (norm_le_pi_norm (x-y) k)) _

end Refinement
end OAI.NumberTheory.Langlands.LatticeModifications.Width
