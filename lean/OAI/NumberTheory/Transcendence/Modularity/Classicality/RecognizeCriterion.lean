module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Exclusion
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# An arithmetic congruence criterion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular CongruenceSubgroup Filter Matrix ModularGroup
open scoped MatrixGroups

namespace Classicality.Recognize

local notation "SLZ" => SL(2, ℤ)

variable {M : ℕ}

private theorem signed_sq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (x : ZMod p) (hx : x ≠ 0) :
    ∃ (s : ℤ) (y : ZMod p), (s = 1 ∨ s = -1) ∧ x = s * y^2 := by
  by_cases h : IsSquare x
  · obtain ⟨y,rfl⟩ := h
    exact ⟨1,y,.inl rfl,by simp [sq]⟩
  have h' : ¬ IsSquare (-1:ZMod p) := by rw [FiniteField.isSquare_neg_one_iff, ZMod.card]; simp [hp]
  have : quadraticChar (ZMod p) (-x) = 1 := by
    rw [← neg_one_mul x, map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr h,
      quadraticChar_neg_one_iff_not_isSquare.mpr h']
    norm_num
  obtain ⟨y,hy⟩ := (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hx)).mp this
  exact ⟨-1,y,.inr rfl, by simp [sq, ← hy]⟩

def Stretch (P : ℤ → ℤ → Prop) (n : ℕ) : Prop :=
  ∀ a c, P a c → P a (n*c)

private theorem arithmetic (P : ℤ → ℤ → Prop) (hM : 0 < M) (h4 : 4 ∣ M)
    (upper : ∀ a c t, P (a+t*c) c → P a c)
    (lower : ∀ a c t, P a (c + M*t*a) → P a c)
    (start : P 1 0)
    (step : ∀ᶠ (l : Nat.Primes) in cofinite, (l.val : ZMod M) = 1 → Stretch P (l.val ^ 2))
    (a c : ℤ) (hac : IsCoprime a (M*c)) (ha : (a : ZMod M) = 1) (hc : c ≠ 0) :
    P a (M*c) := by
  have : NeZero M := ⟨hM.ne'⟩
  have hMc : (M:ℤ)*c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hM.ne') hc
  obtain ⟨p,hp,hp',hp''⟩ := Nat.forall_exists_prime_gt_and_zmodEq M
    (Int.natAbs_ne_zero.mpr hMc) (a := -a)
    (hac.neg_left.of_isCoprime_of_dvd_right (by rw [Int.natCast_natAbs, abs_dvd]))

  rw [Int.modEq_iff_dvd, Int.natCast_natAbs, abs_dvd] at hp''
  obtain ⟨t,ht⟩ := hp''
  have et : a+t*(M*c) = -(p:ℤ) := by rw [mul_comm t, ← ht]; ring
  apply upper _ _ t
  rw [et]
  have pc : IsCoprime (p:ℤ) c := by
    have h := (hac.add_mul_right_left t).of_mul_right_right
    rw [et] at h
    simpa using h.neg_left
  have : Fact p.Prime := ⟨hp'⟩
  have pm : (M:ℤ) ∣ p + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, show (p:ℤ) = -(a+t*(M*c)) by rw [et]; ring]
    simp [ha]
  have p4 : (4:ℤ) ∣ p + 1 := dvd_trans (by exact_mod_cast h4) pm
  have u := ((ZMod.coe_int_isUnit_iff_isCoprime ..).mpr pc).ne_zero
  obtain ⟨s,y,hs,e⟩ := signed_sq p (by omega) c u
  let F := ZMod.chineseRemainder (hp'.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hM hp))
  have yu : IsUnit y :=
    isUnit_iff_ne_zero.mpr (fun h => u (by rw [e,h]; ring))
  have uu : IsUnit (F.symm (y,1)) := IsUnit.map _ (Prod.isUnit_iff.mpr ⟨yu,isUnit_one⟩)

  have ff := frequently_cofinite_iff_infinite.mpr (Nat.infinite_setOfPred_prime_and_eq_mod uu)
  obtain ⟨S,hS,step⟩ := mem_comap.mp (comap_cofinite_le (fun p : Nat.Primes => p.val) step)
  obtain ⟨l,⟨pp,eq⟩,sl⟩ := (ff.and_eventually hS).exists
  replace eq := congrArg F eq
  rw [map_natCast, RingEquiv.apply_symm_apply] at eq
  have h : (p:ℤ) ∣ c - s*l^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [e, show (l:ZMod p) = y from congrArg Prod.fst eq, sub_self]
  obtain ⟨z,hz⟩ := h
  apply lower _ _ z
  rw [show (M:ℤ)*c + M*z*(-p) = ((l^2:ℕ):ℤ)*(M*s) by push_cast; linear_combination (M:ℤ) * hz]
  apply step (a := ⟨l,pp⟩) sl (congrArg Prod.snd eq)
  obtain ⟨r,hr⟩ := pm
  apply upper _ _ (r*s)
  have fin : -(p:ℤ) + r*s*(M*s) = 1 := by
    rcases hs with rfl|rfl <;> linear_combination -hr
  rw [fin]
  apply lower _ _ (-s)
  simpa using start

def Column (H : Subgroup SLZ) (a c : ℤ) : Prop :=
  ∀ γ : SLZ, γ 0 0 = a → γ 1 0 = c → γ ∈ H

theorem gamma_le (hM : 0 < M) (h4 : 4 ∣ M) (H : Subgroup SLZ)
    (hu : ∀ t : ℤ, T^t ∈ H) (hl : ∀ t, lower (M*t) ∈ H)
    (step : ∀ᶠ (l : Nat.Primes) in cofinite,
      (l.val : ZMod M) = 1 → Stretch (Column H) (l.val ^ 2)) :
    Gamma1 M ≤ H := by
  have up (a c t : ℤ) (h : Column H (a+t*c) c) : Column H a c := by
    intro γ ha hc
    apply (H.mul_mem_cancel_left (hu t)).mp
    apply h <;> simp [mul_apply, Fin.sum_univ_two, coe_T_zpow, ha, hc]
  have lo (a c t : ℤ) (h : Column H a (c+M*t*a)) : Column H a c := by
    intro γ ha hc
    apply (H.mul_mem_cancel_left (hl t)).mp
    apply h <;> simp [mul_apply, Fin.sum_univ_two, lower_val, ha, hc, add_comm]
  have start : Column H 1 0 := by
    intro γ ha hc
    have hd := γ.property
    rw [det_fin_two, ha, hc, mul_zero, sub_zero, one_mul] at hd
    have e : γ = T^(γ 0 1) := Subtype.ext (by
      rw [coe_T_zpow]
      exact (eta_fin_two γ.val).trans (by rw [ha,hc,hd]))
    rw [e]
    exact hu _
  have h := arithmetic _ hM h4 up lo start step
  intro γ hγ
  obtain ⟨ha,_,hc⟩ := (Gamma1_mem ..).mp hγ
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
  obtain ⟨c,hc⟩ := hc
  have cp : IsCoprime (γ 0 0) (M*c) := by
    rw [← hc]
    exact ⟨γ 1 1, -(γ 0 1), by rw [neg_mul, ← sub_eq_add_neg, mul_comm, ← det_fin_two]; exact γ.property⟩
  by_cases hz : c = 0
  · rw [hz, mul_zero] at cp
    rw [hz, mul_zero] at hc
    refine lo _ _ 1 ?_ γ rfl hc
    rw [zero_add, mul_one]
    exact h _ _ (cp.of_isCoprime_of_dvd_right (dvd_zero _)) ha
      (isCoprime_zero_right.mp cp).ne_zero
  exact h _ _ cp ha hz γ rfl hc

theorem Stretch.square {P} {n} (h : Stretch P n) : Stretch P (n^2) := by
  intro a c hc
  simpa [sq, mul_assoc] using h _ _ (h _ _ hc)

theorem stretch (H : Subgroup SLZ) {n : ℕ} (hn : 0 < n)
    (h : ∀ γ δ : SLZ, Vmat n * qsl γ = qsl δ * Vmat n → δ ∈ H → γ ∈ H) :
    Stretch (Column H) n := by
  intro a c hp γ ha hc
  obtain ⟨δ,e,v⟩ := factor_qsl a (n * γ 0 1) c (γ 1 1) (det_mul_qsl (Vmat n) γ) (by
    rw [Units.val_mul, val_V hn, val_qsl, ha, hc, mul_fin_two, mul_fin_two]
    simp [mul_comm])
  exact h γ δ e (hp δ (by simp [v]) (by simp [v]))

end Classicality.Recognize
end OAI.NumberTheory.Transcendence.Modularity
