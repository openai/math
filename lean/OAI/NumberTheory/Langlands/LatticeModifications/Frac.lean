module

public import OAI.NumberTheory.Langlands.LatticeModifications.CampusPrune
public import OAI.NumberTheory.Langlands.LatticeModifications.Faster
import OAI.NumberTheory.Langlands.LatticeModifications.BigMicro.Trunc
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Binary workers

Each leaf of index `(k, b)` carries limiting fraction
`2 ^ (-(k + 2))` of the chip width. The leaves are used in pairs.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Topology

namespace WorkerSet

private def bit (w : WorkerSet) (k : ℕ) : ℝ := if w k then (2^(k+1))⁻¹ else 0

private lemma bit_nn (w) (k) : 0 ≤ bit w k := by unfold bit; split <;> positivity

private lemma bit_max (w) (k) : bit w k ≤ bit ⊤ k := by
  change _ ≤ (2^(k+1))⁻¹
  unfold bit; split <;> first | exact le_rfl | positivity

private lemma bit_sum : HasSum (bit ⊤) 1 := by
  convert (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (2:ℝ)⁻¹ < 1)).mul_right
    (2:ℝ)⁻¹ using 1
  · ext k
    change (2^(k+1))⁻¹ = (2:ℝ)⁻¹^k * _
    rw [pow_succ, mul_inv, inv_pow]
  · norm_num

private lemma sum (w : WorkerSet) : HasSum (bit w) w.width :=
  (Summable.of_nonneg_of_le (bit_nn w) (bit_max w) bit_sum.summable).hasSum

public lemma width_nn (w : WorkerSet) : 0 ≤ w.width := tsum_nonneg (bit_nn w)

@[simp]
public lemma width_top : (⊤ : WorkerSet).width = 1 := bit_sum.tsum_eq

public lemma width_le (w : WorkerSet) : w.width ≤ 1 := hasSum_le (bit_max w) (sum w) bit_sum

private lemma full_sum (n : ℕ) : ∑ k ∈ Finset.range n, bit ⊤ k = 1 - (2^n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    change _ + (2^(n+1))⁻¹ = _
    rw [pow_succ,mul_inv]
    ring

private lemma formula (w : WorkerSet) (m : Micro) :
    w.widthAt m =
      (∑ k ∈ Finset.range m.trunc, bit w k) / (1 - (2^m.trunc)⁻¹) := by
  rw [widthAt,Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp [Micro.frac,bit]
  split
  · rw [show k.val+2=k.val+1+1 by omega,pow_succ,mul_inv]
    ring
  · simp

@[simp]
public lemma widthAt_top (m : Micro) : (⊤ : WorkerSet).widthAt m = 1 := by
  rw [formula,full_sum]
  exact div_self (sub_pos.mpr (inv_lt_one_of_one_lt₀
    (one_lt_pow₀ (by norm_num) m.trunc_pos.ne'))).ne'

public lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Micro.frac_sum (m : Micro) : ∑ j, m.frac j = 1 :=
  widthAt_top m

end WorkerSet

namespace WorkerSet

public lemma tendsto_widthAt {I : Type*} {U : UFrame I} {m : I → Micro}
    (hm : BigMicro U m) (w : WorkerSet) :
    Tendsto (fun i => w.widthAt (m i)) U.f (𝓝 w.width) := by
  simp_rw [formula]
  have d := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).inv_tendsto_atTop
  have := (sum w).tendsto_sum_nat.div
    (tendsto_const_nhds (x := 1) |>.sub d) (by norm_num)
  rw [sub_zero,div_one] at this
  exact this.comp hm.trunc

@[simp]
public lemma width_bot : (⊥ : WorkerSet).width = 0 := by
  rw [width]
  simp

public lemma width_mono : Monotone width := by
  intro w v h
  apply hasSum_le _ (sum w) (sum v)
  intro k
  by_cases he : w k
  · have he' : v k := (Bool.le_iff_imp.mp (h k)) he
    simp [bit,he,he']
  · simpa only [bit,ite_eq_right he] using bit_nn v k

public lemma width_bit_le (w : WorkerSet) {k : ℕ} (h : w k) :
    (2^(k+1))⁻¹ ≤ w.width := by
  simpa [bit,h] using le_hasSum (sum w) k (fun j _ => bit_nn w j)

public lemma width_pos {w : WorkerSet} : 0 < w.width ↔ ∃ k, w k = true := by
  constructor
  · contrapose!
    intro h
    rw [show w = ⊥ from funext (fun i => Bool.eq_false_of_not_eq_true (h i)), width_bot]
  · rintro ⟨k,h⟩
    exact lt_of_lt_of_le (by positivity) (width_bit_le _ h)

@[expose] public def tail (n : ℕ) : WorkerSet :=
  fun k => decide (n ≤ k)

public lemma width_tail (n : ℕ) : (tail n).width = (2^n)⁻¹ := by
  have h := bit_sum.sub (sum (tail n))
  have he : 1 - (tail n).width = ∑ k ∈ Finset.range n, bit ⊤ k := by
    rw [← h.tsum_eq, tsum_eq_sum (s := Finset.range n)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      simp [bit,tail,(Finset.mem_range.mp hk).not_ge]
    · intro k hk
      have : n ≤ k := by simpa using hk
      simp [bit,tail,this]
  exact sub_right_injective (he.trans (full_sum n))

public lemma width_le_bit {w : WorkerSet} {k : ℕ} (h : ∀ i < k, w i = false) :
    w.width ≤ (2^k)⁻¹ := by
  rw [← width_tail]
  apply width_mono
  intro i
  by_cases hi : i < k
  · simp [h i hi]
  · simp [tail,not_lt.mp hi]

public lemma exists_bit (w : WorkerSet) (hw : 0 < w.width) :
    ∃ k, w k = true ∧ w.width ≤ (2^k)⁻¹ := by
  have h := width_pos.mp hw
  exact ⟨Nat.find h,Nat.find_spec h,width_le_bit fun _ hi => Bool.eq_false_of_not_eq_true
    (Nat.find_min h hi)⟩

public lemma width_sup {v w : WorkerSet} (h : ∀ k, v k → w k = false) :
    width (v ⊔ w) = v.width + w.width := by
  have H := (sum v).add (sum w)
  convert H.tsum_eq using 1
  rw [width]
  apply tsum_congr
  intro k
  by_cases hk : v k
  · simp [bit,hk,h k hk]
  · simp [bit,Bool.eq_false_of_not_eq_true hk]

end WorkerSet

end OAI.NumberTheory.Langlands.LatticeModifications
