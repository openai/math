module

public import OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.TropicalTransfer
import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.RiemannSpace

/-!
# Slopes of the local heights

Our local-height recipe for divisor D has slope exactly D.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight

open OAI.NumberTheory.Transcendence.Arith Filter

variable {F : Type} [Field F] [Algebra K F]

private lemma loc_single (P Q : Place F) (n : ℤ) :
    loc Q (Finsupp.single P n) = n • detector P Q := by
  rw [loc, Finsupp.liftAddHom_apply_single]
  rfl

public lemma loc_nonneg (Q : Place F) {D : Divisor F} (hD : 0 ≤ D) :
    0 ≤ loc Q D := by
  refine divisor_nonneg_induction (M := fun D => 0 ≤ loc Q D) ?_ ?_ D hD
  · rw [map_zero]
  · intro D _ ih P
    rw [map_add, loc_single, one_smul]
    exact add_nonneg ih (fun v => le_max_left _ _)

variable [IsCurve F]

public lemma ld_tropical [FinitenessOfSupport] (x : F) : Tropical (-divs x) (ld x) := by
  by_cases hx : x = 0
  · have h : ld x = 0 := by
      funext P v
      simp [ld, hx]
    rw [h, hx, divs_zero, neg_zero]
    exact .zero
  exact .of_ne_zero hx


variable [RiemannRochBounds]

private lemma singlePole_spec (P : Place F) :
    P.ord (singlePole P) < 0 ∧ ∀ Q : Place F, Q ≠ P → 0 ≤ Q.ord (singlePole P) := by
  obtain ⟨n, hn, x, hx⟩ := ((eventually_gt_atTop 0).and P.exists_poles_single).exists
  unfold singlePole
  refine Classical.epsilon_spec (p := fun x =>
    P.ord x < 0 ∧ ∀ Q : Place F, Q ≠ P → 0 ≤ Q.ord x) ⟨x, ?_, fun Q hQ => ?_⟩
  · rwa [← poles_apply_pos, hx, Finsupp.single_eq_same]
  · exact poles_apply_eq_zero.mp (by rw [hx, Finsupp.single_eq_of_ne hQ])

private lemma detector_tropical (P : Place F) :
    Tropical (Finsupp.single P 1) (detector P) := by
  have hp : P.ord (parameter P) = 1 := Classical.epsilon_spec P.exists_ord_one
  obtain ⟨hv, hv'⟩ := singlePole_spec P
  have he : Finsupp.single P 1 =
      0 ⊔ (- -divs (parameter P) ⊓ -divs (singlePole P)) := by
    rw [neg_neg]
    apply Finsupp.ext
    intro Q
    simp only [Finsupp.sup_apply, Finsupp.zero_apply, Finsupp.inf_apply, Finsupp.neg_apply,
      divs_apply]
    by_cases h : Q = P
    · subst Q
      rw [Finsupp.single_eq_same, hp]
      omega
    · rw [Finsupp.single_eq_of_ne h]
      specialize hv' Q h
      omega
  rw [he]
  exact Tropical.zero.sup ((ld_tropical _).neg.inf (ld_tropical _))

public lemma loc_tropical (D : Divisor F) : Tropical D (fun Q => loc Q D) := by
  induction D using Finsupp.induction with
  | zero =>
    simp_rw [map_zero]
    exact .zero
  | single_add P n D _ _ ih =>
    simp_rw [map_add, loc_single]
    have ht := (detector_tropical P).zsmul n
    have e : n • (1 : ℤ) = n := by simp
    rw [Finsupp.smul_single, e] at ht
    exact ht.add ih

end OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight
