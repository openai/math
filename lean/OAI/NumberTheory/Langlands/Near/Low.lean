module

public import OAI.NumberTheory.Langlands.Near.Slope

/-!
# The low fractional slab
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands.FF Polynomial

private lemma sparse {R : Type} [Semiring R] (d : ℕ) (a : ℕ → R) :
    ∃ P : R[X], ∀ i, P.coeff i = if i < d then a i else 0 := by
  refine ⟨∑ i ∈ Finset.range d, monomial i (a i), fun i => ?_⟩
  simp [finsetSum_coeff,coeff_monomial]

private lemma tilted {R : Type} [CommSemiring R] (a : R) (P : R[X]) (i : ℕ) :
    (P.comp (C a * X)).coeff i = a^i * P.coeff i := by
  induction P using Polynomial.induction_on' with
  | add _ _ u v => rw [add_comp,coeff_add,u,v,coeff_add,mul_add]
  | monomial j r =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,
      mul_pow,← mul_assoc,← C_pow,← C_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · subst i; exact mul_comm ..
    · rw [mul_zero]

variable [Theory] {p : ℕ} [Fact p.Prime] {I : Region} [I.IsBounded] {H : Type}

private lemma ripple_slope (H : Type) (m k : ℕ) (P : (Glass p I)[X]) :
    ∃ Q : (Glass p I)[X],
      aeval (ridge p I H m) Q = ripple k (aeval (ridge p I H m) P) ∧
      ∀ i, Q.coeff i = (hue p I^k * shade p I m^i - 1) * P.coeff i := by
  refine ⟨C (hue p I^k) * P.comp (C (shade p I m) * X) - P,?_,fun i => ?_⟩
  · rw [map_sub,map_mul,aeval_C,aeval_comp,map_mul,aeval_C,aeval_X,ripple,
      ← aeval_algHom_apply,turn_ridge,shade,Algebra.smul_def,Algebra.smul_def]
  · rw [coeff_sub,coeff_C_mul,tilted,sub_mul,mul_assoc,one_mul]

variable [Group H]

private lemma clear_low (m : ℕ) (P : (Glass p I)[X]) {r : ℝ} (rp : 0 ≤ r)
    (h : ∀ i < p^m, ‖P.coeff i‖ ≤ r) :
    ∃ f ∈ shelf p I H, ‖aeval (ridge p I H m) P - ridge p I H 0 * f‖ ≤ r := by
  obtain ⟨L,e⟩ := sparse (p^m) P.coeff
  obtain ⟨Q,d⟩ : X^(p^m) ∣ P-L := X_pow_dvd_iff.mpr fun i hi => by
    rw [coeff_sub,e,ite_eq_left hi,sub_self]
  refine ⟨_,eval_shelf m Q,?_⟩
  rw [show ridge p I H 0 = aeval (ridge p I H m) (X^(p^m) : (Glass p I)[X]) by
      rw [map_pow,aeval_X,ridge_pow],← map_mul,← map_sub,← d,sub_sub_cancel]
  refine slope_le m L fun i => ?_
  rw [e]
  split
  · exact h i ‹_›
  · simpa using rp

private lemma coeff_heart (m : ℕ) (P : (Glass p I)[X])
    {f : FieldRow p I H} (fz : f (0,1) = 0) :
    ‖P.coeff 0‖ ≤ ‖f - aeval (ridge p I H m) P‖ := by
  simpa [fz,slope_zero] using Row.le (f - aeval (ridge p I H m) P) (0,1)

namespace Gaps

open ArithmeticGeometry.Langlands

variable {K : ℝ} (gap : Gaps p I K)
include gap

lemma low_detect {f g} (hf : f ∈ shelf p I H) (hg : g ∈ shelf p I H) (fz : f (0,1) = 0)
    (k : ℕ) {r : ℝ} (rp : 0 < r) (h : ‖ripple k f - ridge p I H 0 * g‖ ≤ r) :
    ∃ z ∈ shelf p I H, ‖f - ridge p I H 0 * z‖ ≤ K*r := by
  obtain ⟨m,⟨P,d⟩,Q,e⟩ := ((slope_approx hf rp).and (slope_approx hg rp)).exists
  obtain ⟨R,t,c⟩ := ripple_slope H m k P
  have rb : r ≤ K*r := le_mul_of_one_le_left rp.le gap.large
  have small : ‖aeval (ridge p I H m) (R - X^(p^m)*Q)‖ ≤ r := by
    rw [map_sub,t,map_mul,map_pow,aeval_X,ridge_pow]
    refine NA.sub_trans_le ?_ (NA.sub_trans_le h ?_)
    · rw [norm_sub_rev,ripple_sub]
      exact (ripple_le ..).trans d
    · exact mul_gap (ridge_le ..) e
  have low (i) (hi : i < p^m) : ‖P.coeff i‖ ≤ K*r := by
    rcases Nat.eq_zero_or_pos i with rfl|ip
    · exact ((coeff_heart m P fz).trans d).trans rb
    obtain ⟨a,b,q⟩ := gap.fractional k m i ip hi
    have v := (gap.control m _ i).trans small
    rw [coeff_sub,coeff_X_pow_mul',ite_eq_right (not_le.mpr hi),sub_zero,c] at v
    rw [← one_mul (P.coeff i), ← q,mul_assoc]
    exact (norm_mul_le ..).trans (mul_le_mul b v (norm_nonneg _) (zero_le_one.trans gap.large))
  obtain ⟨z,w,s⟩ := clear_low (H:=H) m P (rp.le.trans rb) low
  exact ⟨z,w,NA.sub_trans_le (d.trans rb) s⟩

lemma low_solve {f} (hf : f ∈ shelf p I H) (fz : f (0,1) = 0)
    (k : ℕ) {r b : ℝ} (rp : 0 < r) (rb : r ≤ b) (fb : ‖f‖ ≤ b) :
    ∃ y ∈ shelf p I H, y (0,1) = 0 ∧ ‖y‖ ≤ K*b ∧
      ∃ z ∈ shelf p I H, ‖f - ripple k y - ridge p I H 0 * z‖ ≤ r := by
  obtain ⟨m,P,d⟩ := (slope_approx hf rp).exists
  have bn := rp.le.trans rb
  have kn := zero_le_one.trans gap.large
  have kb := mul_nonneg kn bn
  have eb : ‖aeval (ridge p I H m) P‖ ≤ b := by
    simpa using NA.sub_le fb (d.trans rb)
  let w i := hue p I ^ k * shade p I m ^ i - 1
  have step (i) :
      ∃ x, ‖x‖ ≤ K*b ∧ (i = 0 → x = 0) ∧
        (0 < i → i < p^m → w i * x = P.coeff i) := by
    by_cases h : 0 < i ∧ i < p^m
    · obtain ⟨a,g,e⟩ := gap.fractional k m i h.1 h.2
      refine ⟨a * P.coeff i, (norm_mul_le ..).trans ?_, fun z => (h.1.ne' z).elim,fun _ _ => ?_⟩
      · exact mul_le_mul g ((gap.control m P i).trans eb) (norm_nonneg _) kn
      · rw [← mul_assoc,mul_comm _ a]
        rw [show a*w i = 1 from e,one_mul]
    exact ⟨0,by rwa [norm_zero],fun _ => rfl,fun g e => (h ⟨g,e⟩).elim⟩
  choose x xb x0 xe using step
  obtain ⟨Y,c⟩ := sparse (p^m) x
  obtain ⟨R,t,rc⟩ := ripple_slope H m k Y
  have low (i) (hi : i < p^m) : ‖(P-R).coeff i‖ ≤ r := by
    rw [coeff_sub,rc,c,ite_eq_left hi]
    rcases Nat.eq_zero_or_pos i with rfl | g
    · rw [x0 _ rfl,mul_zero,sub_zero]
      exact (coeff_heart m P fz).trans d
    · change ‖_ - w i * _‖ ≤ _
      rw [xe i g hi, sub_self, norm_zero]
      exact rp.le
  obtain ⟨z,hz,s⟩ := clear_low (H:=H) m (P-R) rp.le low
  rw [map_sub,t] at s
  refine ⟨_,eval_shelf m Y,?_,slope_le m Y ?_,z,hz,NA.sub_trans_le ?_ s⟩
  · rw [slope_zero,c,x0 _ rfl,ite_self]
  · intro i
    rw [c]
    split
    · exact xb _
    · simpa using kb
  · simpa using d

end Gaps
end OAI.NumberTheory.Langlands.Near
