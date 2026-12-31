module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Tree.Contacts
public import OAI.NumberTheory.Langlands.FinPlace.Phase
public import OAI.NumberTheory.Langlands.PlacesContactSum
public import OAI.NumberTheory.Langlands.PNT.Diff
import OAI.NumberTheory.Langlands.FinPlace.PhaseValid
import OAI.NumberTheory.Langlands.FinPlace.Indices

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

/-!
# Contact sum cap by log root discriminant

Use the different contribution as in MS07 wild-contact.
Here we sum over all labels (contact vanishes off row),
using `PlacesContactSum`; thus in the underlying local formula
(Ram.ContactSum) the derivative argument uses a monogenic generator
over the completed rational field, not a uniformizer over the unramified
part. The prime-power and log steps are similar to those in
`PlacesContactSum` and `Period.PierClosure`.
-/

namespace Tree

open Real _root_.NumberField PNT

variable [LocalContactSum] [PDiffLaws]

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinPlace K)

/-- Extend even outside the stack and count all possible contacts from a label.
The sum is precisely the contribution over this rational prime to log root discriminant. -/
theorem sum_contact_le_rootDiscr (a : Gal(K/ℚ)) :
    ∑ j, v.phaseData.contact a j ≤ log (rootDiscr K) := by
  have sum : ∑ j, v.phaseData.contact a j = ∑ g, v.contact g :=
    Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulLeft a)) _ _ fun _ => rfl
  have e := pDiff_eq v
  rw [absRamIndex_eq _ v.p.val, FinPlace.ramIndex_padic_comp] at e
  rw [sum]
  simp_rw [FinPlace.contact_eq]
  have pos : 0 < (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  have pos' : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  rw [← Finset.mul_sum, FinPlace.sum_inertiaNum, ← e, rootDiscr_def, Int.cast_abs,
    log_rpow pos', ← div_eq_inv_mul, pDiff, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mul_comm, logPrime, ← log_pow]
  apply Real.log_le_log (pow_pos (by exact_mod_cast v.p.prop.pos) _)
  rw [← Nat.cast_pow, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact Nat.cast_le.mpr (Nat.le_of_dvd pos (Nat.ordProj_dvd (discr K).natAbs v.p.val))

variable (U : Stack (Gal(K/ℚ))) {w : ℝ}

theorem d_bound (a : Gal(K/ℚ)) :
    d v.phaseData U a ≤ log (rootDiscr K) :=
  le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      v.phaseData_valid.contact_nonneg ..)
    (sum_contact_le_rootDiscr v a)

theorem deep_bound (hw : 0 ≤ w) (a j : Gal(K/ℚ)) (hj : j ∈ U.labels) :
    w * exp U.r * (d v.phaseData U a + v.phaseData.contact a j)
      ≤ w * exp U.r * (2 * log (rootDiscr K)) := by
  rw [two_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hj' : v.phaseData.contact a j ≤ d v.phaseData U a :=
    Finset.single_le_sum (fun x _ => v.phaseData_valid.contact_nonneg a x) hj
  exact add_le_add (d_bound ..) (hj'.trans (d_bound ..))

theorem bill_bound (w : ℝ) (hlen : U.l ≤ U.r) :
    bill v.phaseData U w ≤
      U.total w * (U.r - U.l) * w * exp U.r / 2 * log (rootDiscr K) := by
  have width : exp U.r - exp U.l ≤ (U.r - U.l) * exp U.r := by
    have s := add_one_le_exp (U.l - U.r)
    rw [exp_sub, le_div_iff₀ (exp_pos _)] at s
    linarith
  have pairs : 0 ≤ ∑ a ∈ U.labels, d v.phaseData U a :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => v.phaseData_valid.contact_nonneg ..
  unfold bill
  calc
    _ ≤ w ^ 2 * ((U.r - U.l) * exp U.r) *
        ((∑ _ ∈ U.labels, log (rootDiscr K)) / 2) := by
      have : 0 ≤ U.r - U.l := sub_nonneg.mpr hlen
      gcongr with a
      exact d_bound ..
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Stack.total, Stack.card]
      ring

end Tree
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm
