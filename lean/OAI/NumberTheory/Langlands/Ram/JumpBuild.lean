module

public import OAI.NumberTheory.Langlands.Ram.High
import OAI.NumberTheory.Langlands.Ram.JumpStep
import OAI.NumberTheory.Langlands.IndexTower
import OAI.NumberTheory.Langlands.UnramPart

/-!
# Clearing and amplifying upper jumps

Single-jump step from X^q+aX-π, used in two ways:
1. a uniformizer, q arbitrarily large. Adds p-divisibility with final
   jump as small as desired, useful to clear rational denominators.
2. Keep a equal to a base uniformizer through a tower. Start with a
   tame step q-1 so the successive jumps are 1,2,... in base numbering.

Combining gives arbitrarily large size up through any rational break,
ending there.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Filter
open scoped Topology

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

private lemma resChar_small :
    ‖((resChar K).val : K)‖ ≤ ‖(uniformizer K : K)‖ := by
  have h := (resChar_eq_iff K _).mp rfl
  rw [← ord_pos] at h
  rw [← ord_le_ord, ord_uniformizer]
  generalize ord K _ = d at *
  cases d with
  | top => exact le_top
  | coe d =>
    change (↑(1:ℤ) : WithTop ℤ) ≤ ↑d
    have : 0 < d := WithTop.coe_lt_coe.mp h
    exact WithTop.coe_le_coe.mpr (by omega)

private lemma exists_prime_step {r : ℝ} (hr : 0 < r) (p : ℕ) (hp : p.Prime) :
    ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : LocalFld L) (_ : IsUltrametricDist L)
      (_ : NormedAlgebra K L), Ended K L r ∧ p ∣ ramIndex K L := by
  by_cases hd : (resChar K).val ∣ p
  swap
  · obtain ⟨L,_,_,_,_,he,_⟩ := exists_trinomial K p hp.one_lt 0 (by simp)
    refine ⟨L,_,_,_,inferInstance, Ended.mono ?_ hr.le, by rw [he]⟩
    rwa [ended_zero_iff, traceLoss_eq_zero, he]
  have hpK := (Nat.prime_dvd_prime_iff_eq (resChar K).prop hp).mp hd
  obtain ⟨k,hk⟩ := exists_nat_gt (1/r + 1)
  let q := p^k
  have hq : (1:ℝ)/r + 1 < q := hk.trans
    (by exact_mod_cast (Nat.lt_pow_self hp.one_lt : k < q))
  have hk' : (1:ℝ) < k := (lt_add_of_pos_left _ (one_div_pos.mpr hr)).trans hk
  have hq1 : (1:ℝ) < q := (lt_add_of_pos_left _ (one_div_pos.mpr hr)).trans hq
  obtain ⟨L,_,_,_,_,he,_,_,hend⟩ := exists_jump_step K hp (show q = p^k by rfl)
    (by exact_mod_cast hq1) (uniformizer K) (hpK ▸ resChar_small K)
    (E := 1) (depth_uniformizer K) le_rfl (1 / ((q:ℝ)-1)) (by
      have : (q:ℝ)-1 ≠ 0 := by linarith
      field_simp
      ring)
  have h : 1 / ((q:ℝ)-1) ≤ r := by
    rw [← lt_sub_iff_add_lt, div_lt_iff₀ hr, mul_comm] at hq
    exact (div_le_iff₀ (by linarith)).mpr hq.le
  refine ⟨L,_,_,_,inferInstance,hend.mono h,?_⟩
  have : 1 < k := by exact_mod_cast hk'
  rw [he]
  exact dvd_pow_self p (by omega)

theorem exists_divisible {r : ℝ} (hr : 0 < r) (n : ℕ) (hn : 0 < n) :
    ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : LocalFld L) (_ : IsUltrametricDist L)
      (_ : NormedAlgebra K L), Ended K L r ∧ n ∣ ramIndex K L := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · subst n
      refine ⟨K, inferInstance,inferInstance,inferInstance,inferInstance,?_,one_dvd _⟩
      exact ended_of_size K K (le_antisymm (by simpa [ramIndex_self] using upperSize_le K K r)
        (upperSize_pos K K r))
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd h
    have hm := Nat.pos_of_mul_pos_left hn
    have hlt : m < p*m := by
      simpa using (Nat.mul_lt_mul_of_pos_right hp.one_lt hm)
    obtain ⟨L,_,_,_,_,e,d⟩ := ih m hlt hm
    obtain ⟨M,_,_,_,_,f,k⟩ := exists_prime_step L (hr.trans_le (id_le_psi K L r)) p hp
    refine ⟨M,_,_,_,compNormedAlgebra K L M,(ended_tower K L M _).mpr ⟨e,f⟩,?_⟩
    rw [← ramIndex_mul K L M,mul_comm p]
    exact mul_dvd_mul d k

theorem exists_clear_ended (r : ℚ) (hr : 0 < r) :
    ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : LocalFld L) (_ : IsUltrametricDist L)
      (_ : NormedAlgebra K L), Ended K L r ∧ ∃ n : ℕ, psi K L r = n := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  obtain ⟨L,_,_,_,_,h,m,e⟩ := exists_divisible K hr' r.den r.den_pos
  let z := (m : ℤ) * r.num - traceLoss K L
  have eq : psi K L r = z := by
    have hq : (r.den:ℝ) * r = r.num := by exact_mod_cast r.den_mul_eq_num
    rw [(ended_iff ..).mp h, e, Nat.cast_mul, mul_comm (r.den:ℝ), mul_assoc,hq]
    simp [z]
  have hz : 0 ≤ z := by
    have : (0:ℝ) ≤ z := eq ▸ (psi_nonneg K L).mpr hr'.le
    exact_mod_cast this
  refine ⟨L,_,_,_,inferInstance,h,z.toNat,eq.trans ?_⟩
  exact_mod_cast (Int.toNat_of_nonneg hz).symm

private lemma exists_integer_tower (q k : ℕ) (hk : q = (resChar K).val^k) (hq : 2 < q)
    (n : ℕ) :
    ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : LocalFld L) (_ : IsUltrametricDist L)
      (_ : NormedAlgebra K L),
      ramIndex K L = (q-1)*q^n ∧ Ended K L n ∧ psi K L n + 1 = (q:ℝ)^n ∧
      q-1 ≤ upperSize K L n := by
  have hk' : k ≠ 0 := fun e ↦ by rw [e,pow_zero] at hk; omega
  induction n with
  | zero =>
    obtain ⟨L,_,_,_,_,e,_⟩ := exists_trinomial K (q-1) (by omega) 0 (by simp)
    refine ⟨L,_,_,_,inferInstance,by simpa, ?_,by simp, by simp [e]⟩
    rw [Nat.cast_zero, ended_zero_iff, traceLoss_eq_zero, e]
    intro h
    have hd : (resChar K).val ∣ q := hk.symm ▸ dvd_pow_self _ hk'
    exact (resChar K).prop.not_dvd_one (by simpa only [show q-(q-1) = 1 by omega] using Nat.dvd_sub hd h)
  | succ n ih =>
    obtain ⟨L,_,_,_,_,e,h,ψ,_⟩ := ih
    let a := algebraMap K L (uniformizer K)
    let E : ℝ := ramIndex K L
    have hE : depth L a = ↑E := by
      rw [depth_extension K, depth_algebraMap, depth_uniformizer]
      change _ • (↑(1:ℝ) : WithTop ℝ) = _
      rw [← WithTop.coe_nsmul,nsmul_eq_mul,mul_one]
    have he : E = (q-1)*(q:ℝ)^n := by simp [E,e,show 1 ≤ q by omega]
    have hs : ‖((resChar K).val : L)‖ ≤ ‖a‖ := by
      rw [← map_natCast (algebraMap K L), norm_algebraMap',norm_algebraMap']
      exact resChar_small K
    have hs' : (n:ℝ) < n.succ := by simp
    have hb : psi K L n.succ + 1 = (q:ℝ)^n.succ := by
      have hdiff : psi K L n.succ - psi K L n = E :=
        (h.sub hs'.le).trans (by simp [E])
      rw [he] at hdiff
      rw [pow_succ]
      linarith
    obtain ⟨M,_,_,_,_,e',ψ',k',h'⟩ := exists_jump_step L (resChar K).prop hk (by omega)
      a hs hE (by unfold E; exact_mod_cast ramIndex_pos K L) (psi K L n.succ) (by
        have hq1 : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
        rw [hb,he,pow_succ, eq_div_iff (sub_ne_zero.mpr hq1.ne')]
        ring)
    refine ⟨M,_,_,_,compNormedAlgebra K L M,?_,
      (ended_tower K L M _).mpr ⟨h.mono hs'.le,h'⟩,?_,?_⟩
    · rw [← ramIndex_mul K L M, e,e',pow_succ, mul_assoc]
    · rw [← psi_trans K L M, ψ',hb]
    · rw [← upperSize_mul K L M,h _ hs',one_mul,k']
      omega

lemma exists_integer_large (n N : ℕ) :
    ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : LocalFld L) (_ : IsUltrametricDist L)
      (_ : NormedAlgebra K L), Ended K L n ∧ N ≤ upperSize K L n := by
  have hp := (resChar K).prop.one_lt
  have hq := Nat.lt_pow_self (n := N+2) hp
  obtain ⟨L,_,_,_,_,_,he,_,h⟩ := exists_integer_tower K _ (N+2) rfl (by omega) n
  exact ⟨L,_,_,_,inferInstance,he,by omega⟩

theorem exists_ended_large (r : ℚ) (hr : 0 ≤ r) (N : ℕ) :
    ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : LocalFld L) (_ : IsUltrametricDist L)
      (_ : NormedAlgebra K L), Ended K L r ∧ N ≤ upperSize K L r := by
  rcases hr.eq_or_lt with h|h
  · subst r
    simpa using exists_integer_large K 0 N
  obtain ⟨L,_,_,_,_,he,n,e⟩ := exists_clear_ended K r h
  obtain ⟨M,_,_,_,_,he',hn⟩ := exists_integer_large L n N
  refine ⟨M,_,_,_,compNormedAlgebra K L M, (ended_tower K L M _).mpr ⟨he,e.symm ▸ he'⟩,?_⟩
  rw [← upperSize_mul K L M,e]
  exact hn.trans (Nat.le_mul_of_pos_left _ (upperSize_pos ..))

end OAI.NumberTheory.Langlands.Ram
