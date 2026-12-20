module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Goal
import OAI.NumberTheory.RankCircuits.XL.Quasi.Alphabet
import OAI.NumberTheory.RankCircuits.XL.Quasi.Switch
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Congruence, and proof of modularity criterion
-/


noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.XL.Quasi



namespace Flow
open UpperHalfPlane hiding I
open CongruenceSubgroup PowerSeries Complex ModularForm
open scoped MatrixGroups Real Manifold Topology


open ModularGroup

open Filter

variable {f : Fn} {a : ℕ → ℤ} {n B : ℕ}

lemma eventually_coeff (h : RoughHecke B a) (hf : Shows 1 (intSeries a) f) (F : Family f n)
    (m : ℕ) (hm : m ≠ 0) :
    ∀ᶠ l in atTop, l.Prime → ∀ s : Switch n l, ∀ i < l,
      coeff m (qExpansion n (act f (s.mat i))) = coeff m (qExpansion n (act f S)) := by
  have := F.fin.fintype
  obtain ⟨N,k⟩ := Alphabet.rigid (fun g : orbit f => coeff m (qExpansion n g))
  filter_upwards [eventually_gt_atTop N, eventually_gt_atTop m, eventually_gt_atTop B]
    with l ln lm lb p s i hi
  have nd : ¬l ∣ m := fun d => lm.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) d)
  rw [← s.zero]
  exact k l p ln _ ((primitive_root p.ne_zero).pow_of_coprime m
    (p.coprime_iff_not_dvd.mpr nd).symm)
    (fun r => ⟨_,act_mem _ (s.mat r)⟩) (s.vanished h hf F p lb m nd) i hi

lemma eventually_same (h : RoughHecke B a) (hf : Shows 1 (intSeries a) f) (F : Family f n) :
    ∀ᶠ l in atTop, l.Prime → ∀ s : Switch n l, ∀ i < l, act f (s.mat i) = act f S := by
  have := F.fin.fintype
  have e (g : orbit f) : ∀ᶠ l in atTop, l.Prime → ∀ s : Switch n l, ∀ i < l,
      act f (s.mat i) = g.val → g.val = act f S := by
    by_cases eq : g.val = act f S
    · exact Eventually.of_forall fun _ _ _ _ _ _ => eq
    have fail := mt (F.separate g.property (act_mem f S)) eq
    push Not at fail
    obtain ⟨m,hm,k⟩ := fail
    filter_upwards [eventually_coeff h hf F m hm] with l c p s i hi same
    exact (k (by rw [← same]; exact c p s i hi)).elim
  filter_upwards [eventually_all.mpr e] with l E p s i hi
  exact E ⟨_,act_mem f (s.mat i)⟩ p s i hi rfl

lemma upper_turn {r : PowerSeries ℂ} (hf : Shows 1 r f) (k : ℤ) :
    act f (T^k) = f := by
  funext z
  rw [act_T]
  refine (hf _).unique ((hf z).congr_fun (fun i => ?_))
  unfold Function.Periodic.qParam
  rw [coe_vadd, ofReal_one, div_one, div_one, ofReal_intCast, mul_add, mul_comm _ (k:ℂ),
    exp_add,exp_int_mul_two_pi_mul_I, one_mul]

lemma top_turn {r : PowerSeries ℂ} (hf : Shows 1 r f) (γ : SL(2,ℤ))
    (c : γ 1 0 = 0) (d : γ 1 1 = 1) : act f γ = f := by
  have e := γ.property
  rw [Matrix.det_fin_two,c,d,mul_one,mul_zero,sub_zero] at e
  have eq : γ = T ^ (γ 0 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coe_T_zpow,c,d,e]
  exact (congrArg (act f) eq).trans (upper_turn hf _)

lemma same_lower {r : PowerSeries ℂ} (hf : Shows 1 r f) (γ x : SL(2,ℤ))
    (c : γ 1 0 = x 1 0) (d : γ 1 1 = x 1 1) : act f γ = act f x := by
  have e j : (γ*x⁻¹) 1 j = (1 : SL(2,ℤ)) 1 j := by
    rw [← mul_inv_cancel x]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, c,d]
  have h := top_turn hf (γ*x⁻¹) ((e 0).trans (by simp)) ((e 1).trans (by simp))
  rw [← inv_mul_cancel_right γ x, act_mul, h]

lemma lower_positive (h : RoughHecke B a) (hf : Shows 1 (intSeries a) f)
    (F : Family f n) (γ : SL(2,ℤ)) (cd : (n:ℤ) ∣ γ 1 0) (cp : 0 < γ 1 0) :
    act f γ = f := by
  obtain ⟨k,hk⟩ := cd
  have kp : 0 < k := pos_of_mul_pos_right (hk ▸ cp) (Int.natCast_nonneg n)
  obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le kp.le
  obtain ⟨q,hq⟩ := Int.eq_ofNat_of_zero_le cp.le
  have gcd : IsCoprime (γ 1 1) (q:ℤ) := by
    rw [← hq]
    refine ⟨γ 0 0,-(γ 0 1),?_⟩
    rw [neg_mul,← sub_eq_add_neg]
    exact (Matrix.det_fin_two _).symm.trans γ.property
  obtain ⟨t,ht⟩ := eventually_atTop.mp (eventually_same h hf F)
  obtain ⟨l,b,p,e⟩ := Nat.forall_exists_prime_gt_and_zmodEq (t+n+i) (by omega) gcd
  obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp e.symm
  rw [← hq,sub_eq_iff_eq_add] at hj
  obtain ⟨s⟩ := switch_exists F.pos p (by omega)
  obtain ⟨-,c,d⟩ := s.entries i (by omega) (by omega)
  apply act_inj (T^j)
  rw [upper_turn hf, ← act_mul]
  apply act_inj S
  rw [← act_mul]
  refine (same_lower hf _ (s.mat i) ?_ ?_).trans (ht l (by omega) p s i (by omega))
  · rw [c,hj]
    simp [Matrix.mul_apply,Fin.sum_univ_two,S,coe_T_zpow]
  · rw [d]
    simp [Matrix.mul_apply,Fin.sum_univ_two,S,coe_T_zpow,hk]

lemma act_neg (f : Fn) (γ : SL(2,ℤ)) : act f (-γ) = act f γ := by
  funext z
  rw [act_apply,act_apply,SL_neg_smul,sl_denom,sl_denom]
  simp [-neg_add_rev, ← neg_add,neg_mul]

lemma invariant (h : RoughHecke B a) (hf : Shows 1 (intSeries a) f)
    (F : Family f n) (γ : SL(2,ℤ)) (cd : (n:ℤ) ∣ γ 1 0) :
    act f γ = f := by
  rcases lt_trichotomy 0 (γ 1 0) with pos | z | neg
  · exact lower_positive h hf F γ cd pos
  · have e := γ.property
    rw [Matrix.det_fin_two, ← z,mul_zero,sub_zero] at e
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp e with d | d
    · exact top_turn hf γ z.symm d.2
    rw [← act_neg]
    exact top_turn hf _ (by simp [← z]) (by simp [d.2])
  · rw [← act_neg]
    exact lower_positive h hf F (-γ) (by simpa using cd) (by simpa using neg)

end Flow

open Flow

public theorem criterion : Criterion := by
  constructor
  intro _ _ _ _ hv hp h ha
  obtain ⟨f,hf,m,o⟩ := finite_orbit hv hp h ha
  obtain ⟨n,F⟩ := family o m (hf.holomorphic one_pos)
  exact ⟨n,F.pos,m.hol_of_slash hf F.pos (fun γ hg => invariant h hf F γ
    ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      (CongruenceSubgroup.Gamma_mem.mp hg).2.2.1))⟩

end OAI.NumberTheory.RankCircuits.XL.Quasi
