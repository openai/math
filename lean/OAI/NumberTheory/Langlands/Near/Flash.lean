module

public import OAI.NumberTheory.Langlands.Near.Clear
public import OAI.NumberTheory.Langlands.Near.Leaf
import OAI.ArithmeticGeometry.Langlands.PadicAlg.Binomial

/-!
# Approximate finite-value criterion for distinct leaves
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands

open NearDisc Filter Topology

section
variable (p : ℕ) [Fact p.Prime]
  {A : Type} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A] [NormedAlgebra ℚ_[p] A]

lemma flash {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    {x y : A} (hy : ‖y‖ ≤ 1) (hd : ‖x-y‖ ≤ s) (n : ℕ) :
    ‖x ^ p ^ n - y ^ p ^ n‖ ≤ s * (max s (p:ℝ)⁻¹)^n := by
  let r := max s (p:ℝ)⁻¹
  have sr : s ≤ r := le_max_left ..
  have rn := hs.trans sr
  have ro : r ≤ 1 := max_le hs1 (PadicAlg.pinv_lt_one p).le
  induction n with
  | zero => simpa using hd
  | succ n ih =>
    let t := s * r^n
    have tn : 0 ≤ t := mul_nonneg hs (pow_nonneg rn _)
    have ts : t ≤ s := mul_le_of_le_one_right hs (pow_le_one₀ rn ro)
    have a := PadicAlg.norm_pow_sub_le_max p tn (ts.trans hs1)
      ((norm_pow_le y _).trans (pow_le_one₀ (norm_nonneg _) hy))
      (ih.trans_eq (mul_one t).symm)
    rw [pow_succ, pow_mul, pow_mul, pow_succ _ n, ← mul_assoc]
    rw [one_pow, mul_one] at a
    apply a.trans
    change _ ≤ t*r
    apply max_le
    · apply (pow_le_pow_of_le_one tn (ts.trans hs1)
        (Fact.out (p:=p.Prime)).two_le).trans
      rw [sq]
      exact mul_le_mul_of_nonneg_left (ts.trans sr) tn
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_max_right ..) tn

lemma cauchy_flash {x : A} {m : ℕ} (hm : 0 < m) (hx : ‖x‖ ≤ 1)
    (h : ‖x ^ (p^m) - x‖ < 1) :
    CauchySeq (fun n : ℕ => x ^ ((p^m)^n)) := by
  let s := ‖x ^ (p^m) - x‖
  let r := max s (p:ℝ)⁻¹
  have rn : 0 ≤ r := le_max_of_le_left (norm_nonneg _)
  have ro : r < 1 := max_lt h (PadicAlg.pinv_lt_one p)
  refine cauchySeq_of_le_geometric (r^m) s (pow_lt_one₀ rn ro hm.ne') fun n => ?_
  rw [dist_comm, dist_eq_norm_sub, pow_succ', pow_mul,
    ← pow_mul p m n, ← pow_mul r m n]
  exact flash p (norm_nonneg _) h.le hx le_rfl _

end

variable {p : ℕ} [Fact p.Prime]

lemma flash_bound {q : ℕ} (hq : 1 < q) {x : Cp p} (h : ‖x ^ q - x‖ < 1) : ‖x‖ ≤ 1 := by
  by_contra! hx
  have le := (IsUltrametricDist.norm_add_le_max (x^q-x) x).trans
    (max_le (h.trans hx).le le_rfl)
  rw [sub_add_cancel, norm_pow] at le
  have gt := pow_lt_pow_right₀ hx hq
  rw [pow_one] at gt
  exact gt.not_ge le

namespace Samples
variable [DiskLaw] {H : Type} [Fintype H] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] (S : Samples (analytic p) H)

/-- Approximate flash condition produces a flag that detects value 1
wherever the condition is exact. -/
lemma detect {m : ℕ} (hm : 0 < m) {f} (hf : f ∈ S.A) (hd : ‖f ^ (p^m) - f‖ < 1) :
    ∃ e ∈ S.A, Flag e ∧ ∀ t, f t ^ (p^m) = f t → (e t = 1 ↔ f t = 1) := by
  let q := p ^ m
  have hq : 1 < q := one_lt_pow₀ (Fact.out (p := p.Prime)).one_lt hm.ne'
  have fb : ‖f‖ ≤ 1 := by
    refine Row.bound' fun t => flash_bound hq ?_
    simpa [q] using ((f ^ (p^m) - f).le t).trans_lt hd
  obtain ⟨g, lim⟩ := cauchySeq_tendsto_of_complete (cauchy_flash p hm fb hd)
  have hg := S.disk_closed.mem_of_tendsto lim (Eventually.of_forall (fun _ => pow_mem hf _))
  have gq : g ^ q = g := by
    apply tendsto_nhds_unique_of_eventuallyEq (lim.pow q) (lim.comp (tendsto_add_atTop_nat 1))
    exact Eventually.of_forall fun n => by
      change (f ^ q^n) ^ q = f ^ q^(n+1)
      rw [pow_succ, pow_mul]
  have exact_val (t) (ht : f t ^ q = f t) : g t = f t := by
    apply tendsto_nhds_unique_of_eventuallyEq
      (((Row.continuous_eval t).tendsto _).comp lim) tendsto_const_nhds
    exact Eventually.of_forall fun n => by
      change (f ^ q^n) t = f t
      simp only [Row.pow_apply]
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_mul, ih, ht]
  let k := q-1
  have kz : (k : Cp p) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let e := (k : Cp p)⁻¹ • (g * ∑ i ∈ Finset.range k, g ^ i)
  classical
  have val (t) : e t = if g t = 1 then 1 else 0 := by
    simp only [e, Row.smul_apply, Row.mul_apply, Row.sum_apply, Row.pow_apply, smul_eq_mul]
    split
    · next h => simp [h, kz]
    next h =>
      refine mul_eq_zero_of_right _ ?_
      apply mul_left_cancel₀ (sub_ne_zero.mpr h)
      rw [mul_comm, mul_assoc, geom_sum_mul, mul_sub, mul_one, ← pow_succ',
        show k+1=q by omega, mul_zero, ← Row.pow_apply, gq, sub_self]
  refine ⟨e, S.A.smul_mem (mul_mem hg (S.A.sum_mem (fun _ _ => pow_mem hg _))) _,
    fun t => by rw [val]; split <;> simp, ?_⟩
  intro t ht
  rw [val, exact_val t ht]
  simp

end Samples
end OAI.NumberTheory.Langlands.Near
