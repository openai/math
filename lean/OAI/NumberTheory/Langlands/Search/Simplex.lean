module

public import OAI.NumberTheory.Langlands.Search.Average
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Moments of a simplex bump

We calculate bounds for powers of the positive part of one minus a sum of
independent discrete uniform right endpoints. All we need is an additive
`O(1/mesh)` error. The proof is by upper and lower sums.
-/

namespace OAI.NumberTheory.Langlands.Search

open scoped BigOperators

/-- Right endpoint for the uniform subdivision of the unit interval. -/
@[expose] public noncomputable def rightEnd {m : ℕ} (i : Fin m) : ℝ :=
  ((i.val : ℝ) + 1) / m

public lemma rightEnd_pos {m : ℕ} (i : Fin m) : 0 < rightEnd i :=
  div_pos (by positivity) (Nat.cast_pos.mpr i.pos)

public lemma rightEnd_le {m : ℕ} (i : Fin m) : rightEnd i ≤ 1 := by
  apply (div_le_one (Nat.cast_pos.mpr i.pos)).mpr
  exact_mod_cast (show i.val + 1 ≤ m from i.isLt)

private lemma tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : ℕ) :
    (y - x) * x ^ p * (p + 1 : ℝ) ≤ y ^ (p + 1) - x ^ (p + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have sq := mul_nonneg (mul_nonneg (sq_nonneg (y - x)) (pow_nonneg hx p))
      (by positivity : 0 ≤ (p : ℝ) + 1)
    push_cast
    simp only [pow_succ] at ih ⊢
    linarith only [sq, mul_le_mul_of_nonneg_left ih hy]

private lemma pos_tangent (x y : ℝ) {p : ℕ} (hp : 0 < p) :
    (y - x) * (max x 0) ^ p ≤
      (max y 0) ^ (p + 1) / (p + 1 : ℝ) - (max x 0) ^ (p + 1) / (p + 1 : ℝ) := by
  rw [← sub_div, le_div_iff₀ (by positivity : 0 < (p : ℝ) + 1)]
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, zero_pow hp.ne', zero_pow (Nat.succ_ne_zero _), mul_zero,
      zero_mul, sub_zero]
    exact pow_nonneg (le_max_right ..) _
  · rw [max_eq_left hx]
    refine le_trans ?_ (tangent hx (le_max_right ..) p)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_sub (le_max_left ..) le_rfl) (pow_nonneg hx _)) (by positivity)

private lemma line_avg {m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    (x : ℝ) (hx : x ≤ 1) :
    let a := 𝔼 i : Fin m, max (x - rightEnd i) 0 ^ p
    let b := (max x 0) ^ (p + 1) / (p + 1 : ℝ)
    a ≤ b ∧ b ≤ a + 1 / m := by
  let y (i : ℕ) := x - i / m
  let f (i : ℕ) := max (y i) 0 ^ p
  let g (i : ℕ) := max (y i) 0 ^ (p + 1) / (p + 1 : ℝ)
  let s := Finset.range m
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have y0 : y 0 = x := by simp [y]
  have ym : y m ≤ 0 := sub_nonpos.mpr (by simpa only [div_self hm'])
  have step (i : ℕ) : y i - y (i + 1) = 1 / m := by
    unfold y
    push_cast
    ring
  have ai : (𝔼 i : Fin m, max (x - rightEnd i) 0 ^ p) =
      ∑ i ∈ s, f (i + 1) / m := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    congr 1
    simpa [s, f, y, rightEnd] using Fin.sum_univ_eq_sum_range (fun i => f (i + 1)) m
  have bi : (∑ i ∈ s, (g i - g (i + 1))) = (max x 0) ^ (p + 1) / (p + 1 : ℝ) := by
    have gm : g m = 0 := by simp [g, max_eq_right ym]
    rw [Finset.sum_range_sub', gm, sub_zero]
    exact congrArg (fun z => max z 0 ^ (p + 1) / (p + 1 : ℝ)) y0
  dsimp only
  rw [ai, ← bi]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [div_eq_inv_mul, ← one_div, ← step i]
    exact pos_tangent _ _ hp
  · calc
      _ ≤ ∑ i ∈ s, f i / m := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [div_eq_inv_mul, ← one_div, ← step i]
        rw [← neg_le_neg_iff, neg_sub, ← neg_mul, neg_sub]
        exact pos_tangent _ _ hp
      _ ≤ _ := by
        rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib,
          Finset.sum_range_sub' (fun i => f i / m)]
        rw [← sub_div]
        have fm : f m = 0 := by simp [f, max_eq_right ym, hp.ne']
        rw [fm, sub_zero]
        exact div_le_div_of_nonneg_right (pow_le_one₀ (le_max_right ..)
          (max_le (y0.trans_le hx) zero_le_one)) (by positivity)

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
  {m : ℕ} (hm : 0 < m) (y : ∀ i, X i → Fin m)
  (uniform : ∀ i (f : Fin m → ℝ), 𝔼 z, f (y i z) = 𝔼 j, f j)

private noncomputable def level (s : Finset ι) (x : ∀ i, X i) :=
  1 - ∑ i ∈ s, rightEnd (y i (x i))

private noncomputable def moment (s : Finset ι) (p : ℕ) :=
  𝔼 x, max (level y s x) 0 ^ p

include hm uniform in
private lemma recur {s : Finset ι} {i} (hi : i ∉ s)
    {p : ℕ} (hp : 0 < p) :
    moment y (insert i s) p ≤ moment y s (p + 1) / (p + 1 : ℝ) ∧
    moment y s (p + 1) / (p + 1 : ℝ) ≤ moment y (insert i s) p + 1 / m := by
  have upper (x) : level y s x ≤ 1 := sub_le_self _
    (Finset.sum_nonneg fun _ _ => (rightEnd_pos _).le)
  have step (x) (z : X i) :
      level y (insert i s) (Function.update x i z) = level y s x - rightEnd (y i z) := by
    rw [level, level, Finset.sum_insert hi, Function.update_self, add_comm, ← sub_sub]
    congr 2
    exact Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (fun (e : j = i) => hi (e ▸ hj))]
  have eq : moment y (insert i s) p =
      𝔼 x, 𝔼 j : Fin m, max (level y s x - rightEnd j) 0 ^ p := by
    rw [moment, ← avg_update _ i]
    simp only [step]
    exact avg_congr fun x => uniform i (fun j => max (level y s x - rightEnd j) 0 ^ p)
  rw [eq, moment, Finset.expect_div]
  constructor
  · exact avg_mono fun x => (line_avg hm hp _ (upper x)).1
  · have h := avg_mono fun x => (line_avg hm hp _ (upper x)).2
    rwa [Finset.expect_add_distrib, Fintype.expect_const] at h

include hm uniform in
/-- The right endpoint approximation errs below by at most the dimension divided
by the mesh resolution. -/
public lemma simplex_est (s : Finset ι) {p : ℕ} (hp : 0 < p) :
    let a := 𝔼 x : (∀ i, X i), max (1 - ∑ i ∈ s, rightEnd (y i (x i))) 0 ^ p
    let b := (p.factorial : ℝ) / (p + s.card).factorial
    a ≤ b ∧ b ≤ a + s.card / m := by
  let val (d p : ℕ) := (p.factorial : ℝ) / (p + d).factorial
  change moment y s p ≤ val s.card p ∧
    val s.card p ≤ moment y s p + s.card / m
  induction s using Finset.induction_on generalizing p with
  | empty =>
    have ne : (p.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos p)).ne'
    simp [moment, level, val, ne]
  | @insert i s hi ih =>
    obtain ⟨ha, hb⟩ := ih (Nat.zero_lt_succ p)
    obtain ⟨hc, hd⟩ := recur hm y uniform hi hp
    have pos : 0 < (p : ℝ) + 1 := by positivity
    have e : val (s.card + 1) p = val s.card (p + 1) / (p + 1 : ℝ) := by
      unfold val
      rw [show p + (s.card + 1) = p + 1 + s.card from by omega,
        Nat.factorial_succ p, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    rw [Finset.card_insert_of_notMem hi, e]
    constructor
    · exact hc.trans (div_le_div_of_nonneg_right ha pos.le)
    · refine (div_le_div_of_nonneg_right hb pos.le).trans ?_
      rw [add_div, Nat.cast_add, Nat.cast_one, add_comm (s.card : ℝ), add_div, ← add_assoc]
      exact add_le_add hd (div_le_self (by positivity) (by simp))

end Cube
end OAI.NumberTheory.Langlands.Search
