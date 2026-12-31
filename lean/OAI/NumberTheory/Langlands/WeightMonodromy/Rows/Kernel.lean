module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Congr
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.GroupTheory.Index
import OAI.ArithmeticGeometry.Langlands.Word.Card
import Mathlib.Topology.MetricSpace.Ultra.Pi
import OAI.NumberTheory.Langlands.LocalFieldBase

/-!
# Finite quotient tower by row congruences
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Rows

open ArithmeticGeometry.Langlands

open Word

variable {G K : Type} [Group G] [TopologicalSpace G]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  (R : Rows G K)

/-- Kernel tower. -/
def kernel (n : ℕ) : OpenSubgroup G where
  carrier := {g | R.Congr n g 1}
  one_mem' := Congr.refl _
  mul_mem' {x y} hx hy := by
    change R.Congr n _ 1 at hx hy ⊢
    simpa using hx.mul hy
  inv_mem' {x} hx := by
    change R.Congr n _ 1 at hx ⊢
    simpa using hx.inv
  isOpen' := by
    simp_rw [congr_iff, ← dist_eq_norm_sub]
    have hp : 0 < ((resChar K).val : ℝ) := Nat.cast_pos.mpr (resChar K).property.pos
    apply IsOpen.preimage R.continuous_row (t := Metric.closedBall _ _)
    exact IsUltrametricDist.isOpen_closedBall _ (by positivity)

variable {R} {n : ℕ} {x y : G}

theorem mem_kernel : x ∈ R.kernel n ↔ R.Congr n x 1 := Iff.rfl

instance (R : Rows G K) (n : ℕ) : (R.kernel n).toSubgroup.Normal where
  conj_mem x hx y := by
    change R.Congr n _ 1 at hx ⊢
    simpa using (hx.mul_left y).mul_right y⁻¹

theorem antitone_kernel (R : Rows G K) : Antitone R.kernel :=
  fun _ _ h _ hx => (mem_kernel.mp hx).mono h

theorem congr_iff_kernel : R.Congr n x y ↔ x⁻¹ * y ∈ R.kernel n := by
  rw [mem_kernel]
  constructor
  · intro h
    simpa using h.symm.mul_left x⁻¹
  · intro h
    simpa using h.symm.mul_left x

theorem ker_act_le (R : Rows G K) (n : ℕ) :
    R.act.ker ≤ (R.kernel n).toSubgroup := by
  intro x hx
  apply congr_of_act
  rw [MonoidHom.mem_ker.mp hx, map_one]

theorem index_kernel (R : Rows G K) :
    ∃ C : ℕ, ∀ n, (R.kernel n).toSubgroup.index ≤ C ^ n := by
  classical
  refine ⟨(resChar K).val ^ (absDegree K * Fintype.card R.ι), fun n => ?_⟩
  let f (x : G ⧸ (R.kernel n).toSubgroup) := redVec n (R.row x.out)
  have hi : Function.Injective f := by
    intro x y h
    rw [← Quotient.out_eq' x, ← Quotient.out_eq' y]
    exact QuotientGroup.eq.mpr (congr_iff_kernel.mp h)
  refine (Nat.card_le_card_of_injective f hi).trans (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Word.card,
    ← pow_mul, ← pow_mul, mul_comm _ n, mul_assoc]

end OAI.NumberTheory.Langlands.WeightMonodromy.Rows

/-!
## Isolation at other primes
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Rows

open LinearAlgebra.Langlands

variable {G K : Type} [Group G] [TopologicalSpace G]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {R : Rows G K} {g : G}

theorem Congr.norm_act_sub {n : ℕ} {g h : G} (hgh : R.Congr n g h) (x : R.ι → K) :
    ‖R.act g x - R.act h x‖ ≤ (((resChar K).val : ℝ) ^ n)⁻¹ * ‖x‖ := by
  refine norm_map_le_mul_of_basisFun (R.act g - R.act h) (by positivity) (fun i => ?_) x
  rw [LinearMap.sub_apply, R.act_basisFun, R.act_basisFun]
  exact congr_iff.mp (hgh.mul_right _)

private theorem pow_error (hg : g ∈ R.kernel 1) (i : ℕ) :
    ‖(R.row (g ^ i) - R.row 1) - (i : K) • (R.row g - R.row 1)‖ ≤
      ((resChar K).val : ℝ)⁻¹ * ‖R.row g - R.row 1‖ := by
  induction i with
  | zero =>
    rw [pow_zero, sub_self, Nat.cast_zero, zero_smul, sub_zero, norm_zero]
    positivity
  | succ i ih =>
    have h := (mem_kernel.mp (pow_mem hg i)).norm_act_sub (R.row g - R.row 1)
    rw [map_one, Module.End.one_apply, map_sub, R.act_row, R.act_row, mul_one, pow_one] at h
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    have hs := (IsUltrametricDist.norm_add_le_max ..).trans (max_le ih h)
    refine le_trans (le_of_eq (congrArg norm ?_)) hs
    abel

/-- Inside the depth-one subgroup, powers prime to the residue characteristic
reflect membership in every kernel. -/
theorem isolated_kernel {m n : ℕ} (h : (resChar K).val.Coprime m)
    (hg : g ∈ R.kernel 1) (hm : g ^ m ∈ R.kernel n) :
    g ∈ R.kernel n := by
  have hp : ((resChar K).val : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (resChar K).property.one_lt)
  have hn := norm_natCast_one_of_coprime K (by rw [norm_resChar]; exact hp) h
  rw [mem_kernel, congr_iff] at hm ⊢
  by_contra! hlt
  let x := R.row (g ^ m) - R.row 1
  let y := (m : K) • (R.row g - R.row 1)
  have he : ‖x - y‖ < ‖R.row g - R.row 1‖ :=
    lt_of_le_of_lt (pow_error hg m)
      (mul_lt_of_lt_one_left ((norm_nonneg _).trans_lt (hm.trans_lt hlt)) hp)
  have hle := IsUltrametricDist.norm_add_le_max x (-(x - y))
  rw [← sub_eq_add_neg, norm_neg, sub_sub_cancel] at hle
  have hh : ‖y‖ < ‖R.row g - R.row 1‖ :=
    hle.trans_lt (max_lt (hm.trans_lt hlt) he)
  change ‖(m : K) • (R.row g - R.row 1)‖ < _ at hh
  rw [norm_smul, hn, one_mul] at hh
  exact lt_irrefl _ hh

end OAI.NumberTheory.Langlands.WeightMonodromy.Rows
