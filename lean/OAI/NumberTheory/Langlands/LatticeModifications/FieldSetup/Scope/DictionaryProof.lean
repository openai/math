module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dictionary
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.MatchEquiv
import OAI.NumberTheory.Langlands.FinPlace.Absolute
import OAI.NumberTheory.Langlands.FinPlace.Valuation
import OAI.NumberTheory.Langlands.FinPlace.Residue
import Mathlib.FieldTheory.Finite.GaloisField

/-! Residue entries for the dictionary. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Matrix MGL _root_.OAI.NumberTheory.Langlands.Witt Rep
open scoped Laurent.PAdic

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p)

variable (σ : S.Emb)

private lemma in_fil (x : integers (l.above σ).1.Comp) :
    (l.sound σ x).Fil 0 := by
  rw [Laurent.fil_iff_norm_le, Laurent.radius_coe, neg_zero, zpow_zero,
    (l.isometry_sound σ).norm_map_of_map_zero (map_zero _)]
  exact x.prop

private def dig : integers (l.above σ).1.Comp →+* l.ground.k where
  toFun x := (l.sound σ x).digit 0
  map_zero' := by change (l.sound σ 0).digit _ = _; rw [map_zero, Laurent.digit_zero]
  map_one' := by change (l.sound σ 1).digit _ = _; rw [map_one, Laurent.digit_one, ite_eq_left rfl]
  map_add' x y := by
    change (l.sound σ (x.1 + y.1)).digit _ = _
    rw [map_add]
    exact (in_fil l σ x).digit_add (in_fil l σ y)
  map_mul' x y := by
    change (l.sound σ (x.1 * y.1)).digit _ = _
    rw [map_mul]
    exact (in_fil l σ x).digit_mul (in_fil l σ y)

private def digRes : resField (l.above σ).1.Comp →+* l.ground.k :=
  Ideal.Quotient.lift _ (dig l σ) (by
    intro x hx
    rw [integers.mem_maximalIdeal] at hx
    by_contra hz
    exact hx.ne (by
      rw [← (l.isometry_sound σ).norm_map_of_map_zero (map_zero _),
        Laurent.norm_eq_zpow (Laurent.ord_eq_iff.mpr ⟨in_fil l σ x, hz⟩), neg_zero,
        zpow_zero]))

open Polynomial FiniteField in
private lemma finite_range {K L : Type} [Field K] [Field L] [Finite K] (f : K →+* L) :
    Set.range f = {x | x ^ Nat.card K = x} := by
  let := Fintype.ofFinite K
  ext x
  constructor
  · rintro ⟨x,rfl⟩
    rw [Set.mem_ofPred, ← map_pow, Nat.card_eq_fintype_card, pow_card]
  · intro hx
    refine (splits_X_pow_nat_card_sub_X (K := K)).mem_range_of_isRoot (i := f)
      (X_pow_card_sub_X_ne_zero _ (by exact Finite.one_lt_card)) ?_
    simpa [IsRoot, sub_eq_zero] using hx

private lemma cardP :
    resCard (l.above σ).1.Comp = p.val ^ Function.minimalPeriod l.perm σ := by
  rw [FinPlace.resCard_comp, FinPlace.q_eq, l.perm_period, FinPlace.inertiaDeg_rat,
      (l.above σ).property]

include l in
private lemma uniform (v : AbovePrime F p) : IsUnif (p.val : v.1.Comp) := by
  have := v.1.ord_comp_p
  rwa [← FinPlace.ramIdx_rat, l.unramF, Nat.cast_one, v.property] at this

public lemma makeDictionary : Nonempty l.Dictionary := by
  exact ⟨{
    continuous_localize := by
      rw [localize, dite_eq_left l.local_match]
      exact l.local_match.choose.continuous
    continuous_rise := by
      rw [rise, dite_eq_left l.local_match]
      exact l.local_match.choose.symm.continuous
    localize_rise g := by
      rw [localize, dite_eq_left l.local_match, rise, dite_eq_left l.local_match]
      exact l.local_match.choose.apply_symm_apply g
    rise_localize j := by
      rw [localize, dite_eq_left l.local_match, rise, dite_eq_left l.local_match]
      exact l.local_match.choose.symm_apply_apply j
    localize_mem := l.sound_unit
    emb := l.sound
    isometry_emb := l.isometry_sound
    theta_emb := by intros; rw [sound_rat, theta_sender]
    map_localize σ j := l.sound_localize j σ
    isUnif := uniform l
    card := cardP l
    res := digRes l
    digit_zero _ _ := rfl
    range_res σ := by rw [← cardP]; exact finite_range _
  }⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
