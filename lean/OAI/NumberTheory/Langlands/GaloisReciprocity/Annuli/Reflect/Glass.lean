module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle.Read
public import OAI.ArithmeticGeometry.Langlands.PlusSt.SplitFrame
import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Reflect.Point
import OAI.RingTheory.Langlands.LogLimit

/-!
# Reflection of divisibility from de Rham jets
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands OAI.RingTheory.Langlands FF Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Reflect

open Disc Axle PlusSt PlusSt

variable (p : ℕ)[Fact p.Prime][Theory][Theta][Divisors](a : ℕ)

def glassT := arrive p a (t p (Cp p) _)

lemma regular : IsRegular (glassT p a) := by
  obtain ⟨u, e⟩ := (pin_t p a).symm
  rw [glassT, ← e]
  exact (pin_reg p a).mul u.isUnit.isRegular

lemma point : PrincipalPoint (ev p a) (glassT p a) where
  surjective x := by obtain ⟨y, h, _⟩ := ev_lift p a x; exact ⟨y, h⟩
  eq_zero_iff x := by rw [← pin_dvd, glassT, (pin_t p a).dvd_iff_dvd_left]

variable [TLaws][PeriodRings][PeriodRingModel][PeriodRealization]

lemma glass_exists : ∃ g : Pad p a →ₐ[ℚ_[p]] BdRPlus p,
    (∀ x, BdRPlus.theta p (g x) = ev p a x) ∧
    ∀ x, g (arrive p a x) = BdRPlus.ofCircle p x :=
  factor (BdRPlus.hull p) (arrive p a) (point p a) (ev_arrive p a) (regular p a)

def glass := (glass_exists p a).choose

lemma theta_glass (x) : BdRPlus.theta p (glass p a x) = ev p a x :=
  (glass_exists p a).choose_spec.1 x

lemma glass_arrive (x) : glass p a (arrive p a x) = BdRPlus.ofCircle p x :=
  (glass_exists p a).choose_spec.2 x

lemma glass_T : glass p a (glassT p a) = BdRPlus.t p := by
  rw [glassT, glass_arrive, BdRPlus.ofCircle_t]

lemma pow_dvd (x) (n : ℕ) : BdRPlus.t p ^ n ∣ glass p a x ↔ glassT p a ^ n ∣ x := by
  rw [← glass_T p a]
  apply (point p a).pow_dvd_map (glass p a) (theta_glass p a)
  rw [glass_T]; exact BdRPlus.dvr _

lemma glass_bulb : glass p a (bulb p a) = BdRPlus.ofCircle p (BSt.ratio p) := by
  rw [bulb, map_smul, glass_arrive, BSt.ratio, map_smul]
  rw [pp, zpow_neg, zpow_one]; rfl

lemma glass_pole (ha : 0 < a) :
    glass p a (pole p a) = (BdRPlus.dvr p).log (BdRPlus.ofCircle p (BSt.ratio p)) := by
  have e : ev p a (bulb p a) = 1 := by
    rw [← sub_eq_zero, ← map_one (ev p a), ← map_sub, bulb_sub, map_smul,
      arrive_bar, map_smul, ev_pin, smul_zero, smul_zero]
  rw [← glass_bulb p a]
  apply (BdRPlus.dvr p).sep_sub
  intro n
  have i : Isometry (fun y => pin p a ^ n * y) := by
     induction n with
     | zero => simp only [pow_zero, one_mul]; exact isometry_id
     | succ n ih =>
       simpa [Function.comp_def, pow_succ, mul_assoc] using ih.comp (pin_iso p a)
  have v : Tendsto (logTrunc (bulb p a)) atTop (𝓝 (pole p a)) :=
    (hasSum_pLog p (bulb_close ha)).tendsto_sum_nat
  have j : pin p a ^ n ∣ pole p a - logTrunc (bulb p a) n := by
    have g := v.sub_const (logTrunc (bulb p a) n)
    refine Exists.imp (fun _ => Eq.symm) (i.isClosedEmbedding.isClosed_range.mem_of_tendsto g ?_)
    filter_upwards [eventually_ge_atTop n] with m h
    have b : pin p a ∣ 1 - bulb p a := by rw [pin_dvd, map_sub, e, map_one, sub_self]
    exact Exists.imp (fun _ => Eq.symm)
      ((pow_dvd_pow _ (Nat.le_succ n)).trans (logTrunc_approx b h))
  rw [← (pin_t p a).pow_pow.dvd_iff_dvd_left] at j
  have d := (pow_dvd p a _ n).mpr j
  rw [map_sub, map_logTrunc ℚ_[p]] at d
  have u := dvd_sub d ((BdRPlus.dvr p).log_mod (by rw [theta_glass, e]) n)
  rw [sub_sub_sub_cancel_right] at u
  exact u

lemma glass_view (ha : 0 < a) (x) : glass p a (view p a x) = toDRPlus p x := by
  induction x using Polynomial.induction_on' with
  | add _ _ h k => simp only [map_add, h, k]
  | monomial =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      view_C, view_X, dawn, AlgHom.comp_apply, glass_arrive, glass_pole p a ha,
      toDRPlus, Polynomial.aevalTower_C, Polynomial.aevalTower_X]


end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Reflect
