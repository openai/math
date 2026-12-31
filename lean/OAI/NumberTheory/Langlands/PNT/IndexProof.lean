module

public import OAI.NumberTheory.Langlands.PNT.IndexBound.Index
public import OAI.NumberTheory.Langlands.HeckePNT
import OAI.NumberTheory.Langlands.PNT.ClassQuotient.Fourier
import OAI.NumberTheory.Langlands.PNT.Down
import OAI.NumberTheory.Langlands.PNT.Operations
import OAI.NumberTheory.Langlands.PNT.HasPrimeLaw.Windows

/-!
# Index bound from finite-order Hecke prime theorem

Compare weighted prime counts in the base (finite quotient Fourier
expansion around the trivial class; main term 1) and upstairs
(prime ideal theorem). Almost all degree-one places upstairs sit
above a prime which contributes the full size of the quotient below;
and all contributions below are nonnegative.
-/

public section

namespace OAI.NumberTheory.Langlands.PNT
open Real Finset Module _root_.Filter

private theorem compare {ι : Type} {S : Size ι} {f g : ι → ℝ} {a b : ℝ}
    (hf : HasPNT S f a) (hg : HasPNT S g b) (h : f ≤ g) : a ≤ b := by
  refine le_of_tendsto_of_tendsto hf.theta_limit hg.theta_limit ?_
  filter_upwards [eventually_ge_atTop 0] with X hX
  exact smul_le_smul_of_nonneg_left (sum_le_sum fun i _ =>
    smul_le_smul_of_nonneg_left (h i) (S.L_pos i).le) (inv_nonneg.mpr hX)

open Classical in
theorem indexBound_of [IdealTheorem]
    (hc : ∀ (F : Type) [Field F] [NumberField F] (η : HeckeChar F), IsOfFinOrder η →
      HasPNT (ideals F) η.atPrime (if η = 1 then 1 else 0)) :
    IndexBound where
  upper K L _ _ _ _ _ U hU h := by
    let G := IdeleClass K ⧸ U
    change Nat.card G ≤ _
    by_cases h0 : Nat.card G = 0
    · rw [h0]; exact Nat.zero_le _
    have : Finite G := Nat.finite_of_card_ne_zero h0
    have : DiscreteTopology G := QuotientGroup.discreteTopology_iff.mpr hU
    let P : ClassQuotient K G :=
      ⟨QuotientGroup.mk' U, (IsLocallyConstant.iff_continuous _).mpr continuous_quotient_mk',
        QuotientGroup.mk'_surjective U⟩
    let n : ℝ := Nat.card G
    have base := P.sample_law 1 Rate.std (fun χ => hc K _ (P.finiteOrder χ))
    let f := fun w : FinPlace L =>
      if w.q = w.p.val ∧ P.sample 1 (w.restrict (algebraMap K L)) = n then n else 0
    have up : HasPNT (ideals L) f (n • (1 : ℝ)) := by
      refine ((IdealTheorem.degree_one L).smul n).congr_cofinite ?_
      filter_upwards [eventually_degreeOne_iff.mp h] with w hw
      by_cases hq : w.q = w.p.val
      · have he (x) : P.pr (IdeleClass.single (w.restrict (algebraMap K L)).toPlace x) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (hw hq x)
        have he' : P.image (w.restrict (algebraMap K L)) = 1 := he _
        simp [f,hq,P.sample_eq _ 1 (fun x _ => he x),he',n]
      · simp [f,hq]
    have hq (w) : f w ≠ 0 → w.q = w.p.val := by
      contrapose!
      intro hw
      simp [f,hw]
    suffices n • (1:ℝ) ≤ (finrank K L : ℝ) • (1:ℝ) by simpa [n]
    refine compare (up.of_theta_eq (fun X _ => theta_down K f hq X)) (base.smul _) ?_
    intro v
    refine (sum_le_card_nsmul _ _ (P.sample 1 v) ?_).trans ?_
    · intro w hw
      rw [← (w.mem_over ..).mp hw]
      unfold f
      split
      · next h => exact h.2.ge
      · exact P.sample_nonneg ..
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (over_card_le L v)) (P.sample_nonneg ..)

end OAI.NumberTheory.Langlands.PNT
