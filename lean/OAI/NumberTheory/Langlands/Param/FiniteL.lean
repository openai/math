module

public import OAI.NumberTheory.Langlands.Param.FiniteLDefs
public import OAI.NumberTheory.Langlands.UnitaryDefs
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.Param.Detector

/-!
# Local nonarchimedean L-factor
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open WeilDegree MerUnits

variable {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W] (P Q : Param (W × SU2))

@[simp] theorem L_zero : (0 : Param (W × SU2)).L = 1 := by simp [L]

@[simp] theorem L_add : (P + Q).L = P.L * Q.L := by simp [L]

@[simp] theorem L_multiset_sum (s : Multiset (Param (W × SU2))) :
    s.sum.L = (s.map (·.L)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih => simp [ih]

@[simp] theorem L_sum {ι : Type*} (s : Finset ι) (p : ι → Param (W × SU2)) :
    (∑ i ∈ s, p i).L = ∏ i ∈ s, (p i).L := by
  change (s.val.map p).sum.L = (s.val.map (fun i => (p i).L)).prod
  rw [L_multiset_sum, Multiset.map_map]
  rfl

@[simp] theorem L_nsmul (n : ℕ) (x : Param (W × SU2)) :
    (n • x).L = x.L ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, L_add, ih, pow_succ]

theorem L_one : (1 : Param (W × SU2)).L = (MerUnits.eulerPoly (q W) 1)⁻¹ := by simp [L]

@[simp] theorem L_twist (s : ℂ) : (P.twist s).L = P.L.translate s := by
  rw [L, L, eulerRoots_twist, translate_ofRoots one_lt_q]

theorem L_sp (A : Param W) (h : ℕ) :
    (A.sp h).L = (A.sp 0).L.translate (h/2) := by
  rw [L, L, eulerRoots_sp_zero, eulerRoots_sp, translate_ofRoots one_lt_q, neg_div]

theorem L_apply (s : ℂ) : P.L s = (P.euler.eval ((q W : ℂ) ^ (-s)))⁻¹ := by
  rw [L, ofRoots_apply one_lt_q, eval_euler]

theorem ord_L_nonpos (s : ℂ) : P.L.ord s ≤ 0 := by simp [ord_L]

theorem eulerRoots_eq_of_ord_L (h : ∀ s, P.L.ord s = Q.L.ord s) :
    P.eulerRoots = Q.eulerRoots := by
  ext z
  by_cases hn : z = 0
  · rw [hn, Multiset.count_eq_zero.mpr P.zero_notMem_eulerRoots,
      Multiset.count_eq_zero.mpr Q.zero_notMem_eulerRoots]
  have hq : (1 : ℝ) < q W := by exact_mod_cast (one_lt_q (W := W))
  have hlog : Complex.log (q W) ≠ 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by linarith)]
    exact Complex.ofReal_ne_zero.mpr (Real.log_pos hq).ne'
  specialize h (Complex.log z / Complex.log (q W))
  rw [ord_L, ord_L, Complex.cpow_def_of_ne_zero (by exact_mod_cast (by linarith : (q W : ℝ) ≠ 0)),
    mul_div_cancel₀ _ hlog, Complex.exp_log hn] at h
  simpa using h

theorem L_eq_iff : P.L = Q.L ↔ P.eulerRoots = Q.eulerRoots :=
  ⟨fun h => eulerRoots_eq_of_ord_L P Q (by rw [h]; simp),
   fun h => by rw [L, L, h]⟩

variable {P}

theorem Unitary.ord_L_pos (hp : P.Unitary) {s : ℂ} (hs : 0 < s.re) : P.L.ord s = 0 := by
  apply ord_ofRoots_eq_zero one_lt_q
  intro z hz
  exact (hp.norm_eulerRoot_le hz).trans_lt (Real.one_lt_rpow (by exact_mod_cast one_lt_q) hs)

theorem Unitary.ord_L_zero (hp : P.Unitary) :
    P.L.ord 0 = -((1 : Param (W × SU2)).homDim P : ℤ) := by
  rw [ord_L, ← simple_one.mult_eq_homDim]
  congr 2
  simpa using hp.count_eulerRoots 0

end OAI.NumberTheory.Langlands.Param
