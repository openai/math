module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Height
public import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Local

/-!
## Coarse dyadic norm in exp units
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight

variable {K : Type} [Field K]

def level (x : K) : ℤ := sInf {k : ℤ | DyadicBound k x}
def dy (x : K) : ℝ := if x = 0 then 0 else 2 ^ level x

@[simp] lemma dy_zero : dy (0 : K) = 0 := ite_eq_left rfl
lemma dy_pos {x : K} (hx : x ≠ 0) : 0 < dy x := by rw [dy, ite_eq_right hx]; positivity
lemma dy_nn (x : K) : 0 ≤ dy x := by unfold dy; split <;> positivity

variable [NumberField K]

lemma dy_potential (x : K) : ∃ k : ℤ, DyadicBound k x := by
  obtain ⟨m, s, hm, hx⟩ := IsAlgebraic.exists_nsmul_eq (NumberField.RingOfIntegers K)
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic x))
  obtain ⟨k,d,hd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm
  refine ⟨k,k,le_rfl,d,hd,?_⟩
  rw [zpow_natCast, mul_assoc, mul_comm x, ← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.cast_mul,
    ← nsmul_eq_mul, hx]
  exact s.prop

lemma dy_no {a : ℝ} (h : DyadicBound a (1 : K)) : 0 ≤ a := by
  by_contra! hn
  let u : LocalIndex K → ℝ | none => a | some _ => 0
  refine one_ne_zero (exit_zero u 1 isIntegral_one ((tax_neg_iff _).2 ?_) ?_ h)
  · simp [u, hn, Fintype.card_pos, mul_neg_of_pos_of_neg]
  · simp [u]

private lemma dy_bdd {x : K} (hx : x ≠ 0) : BddBelow {k : ℤ | DyadicBound k x} := by
  obtain ⟨l,hl⟩ := dy_potential x⁻¹
  refine ⟨-l, fun k hk => ?_⟩
  have h := hl.mul (show DyadicBound k x from hk)
  rw [inv_mul_cancel₀ hx] at h
  exact_mod_cast neg_le_iff_add_nonneg'.2 (dy_no h)

lemma level_small (x : K) : DyadicBound (level x) x := by
  by_cases hx : x = 0
  · rw [hx]; exact DyadicBound.zero
  · exact Int.csInf_mem (s := {k : ℤ | DyadicBound k x}) (dy_potential x) (dy_bdd hx)

lemma dy_le {x : K} {a : ℝ} : dy x ≤ 2 ^ a ↔ DyadicBound a x := by
  by_cases hx : x = 0
  · rw [hx,dy_zero]; exact iff_of_true (by positivity) DyadicBound.zero
  rw [dy, ite_eq_right hx, ← Real.rpow_intCast, Real.rpow_le_rpow_left_iff (by norm_num)]
  refine ⟨fun h => (level_small _).mono h, ?_⟩
  rintro ⟨k,hk,d⟩
  refine le_trans ?_ hk
  exact_mod_cast csInf_le (dy_bdd hx) (show DyadicBound k x from ⟨k,le_rfl,d⟩)

lemma dy_integral {x : K} (hx : IsIntegral ℤ x) : dy x ≤ 1 := by
  simpa using dy_le.mpr (DyadicBound.of_int hx)

@[simp] lemma dy_one : dy (1 : K) = 1 := by
  apply le_antisymm (dy_integral isIntegral_one)
  rw [dy, ite_eq_right one_ne_zero, ← Real.rpow_intCast]
  exact Real.one_le_rpow (by norm_num) (dy_no (level_small _))

lemma dy_cost : dy (2 : K) ≤ (2:ℝ)⁻¹ := by
  simpa only [Real.rpow_neg_one] using dy_le.mpr (show DyadicBound (-1) (2 : K) from
    ⟨-1,by simp,1,odd_one,by norm_num; exact isIntegral_one⟩)

lemma dy_mul (x y : K) : dy (x*y) ≤ dy x * dy y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  simpa only [dy, ite_eq_right hx, ite_eq_right hy, TensorHeight.two_add, Real.rpow_intCast]
    using dy_le.mpr ((level_small x).mul (level_small y))

private lemma dy_on {x : K} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ a : ℝ, b ≤ 2 ^ a → DyadicBound a x) : dy x ≤ b := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  rw [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) (hb.trans_lt hc)]
  exact dy_le.mpr (h _ (by rw [Real.rpow_logb (by norm_num) (by norm_num) (hb.trans_lt hc)]
                           exact hc.le))

lemma dy_add (x y : K) : dy (x+y) ≤ max (dy x) (dy y) :=
  dy_on ((dy_nn x).trans (le_max_left ..)) fun _ h =>
    (dy_le.mp (max_le_iff.mp h).1).add (dy_le.mp (max_le_iff.mp h).2)

variable {X : Type}

lemma dy_sum [Fintype X] {x : X → K} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, dy (x i) ≤ b) : dy (∑ i, x i) ≤ b :=
  dy_on hb fun _ ha => DyadicBound.sum _ _ fun i _ => dy_le.mp ((h i).trans ha)

lemma dy_bound [Finite X] {x : X → K} {b : ℝ} (hb : 0 < b)
    (h : ∀ i, dy (x i) ≤ b) : DyadicNormBound x b := by
  let := Fintype.ofFinite X
  let a := Real.logb 2 b
  have ha : (2:ℝ) ^ a = b := Real.rpow_logb (by norm_num) (by norm_num) hb
  choose d hd hInt using fun i => (dy_le.mp ((h i).trans ha.ge)).at_floor
  refine ⟨-⌊a⌋, ∏ i, d i, Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
    (fun i _ => hd i), ?_, fun i => ?_⟩
  · rw [neg_neg, ← Real.rpow_intCast]
    exact (two_mono (Int.floor_le _)).trans ha.le
  · rw [neg_neg, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Nat.cast_mul, ← mul_assoc]
    exact (hInt i).mul (isIntegral_natCast _)

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
