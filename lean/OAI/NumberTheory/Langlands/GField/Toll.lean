module

public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.FinPlace.ContactBasic

import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.FinPlace.EventuallyRam

/-!
# Total contact in valuation units

For Paper 9 LOCAL color guard costs.
-/

public noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands.GField

variable (F : GField)

/-- Sum of contacts in valuation units; i.e., different valuation. -/
def toll (p : Nat.Primes) : ℝ :=
  ∑ g : F.G, (FinPlace.p_surjective (K := F) p).choose.inertiaNum g

lemma toll_nonneg (p : Nat.Primes) : 0 ≤ F.toll p :=
  Finset.sum_nonneg fun _ _ => FinPlace.inertiaNum_nonneg ..

private lemma sum_eq (v w : FinPlace F) (h : v.p = w.p) :
    ∑ g : F.G, w.inertiaNum g = ∑ g : F.G, v.inertiaNum g := by
  have he : v.restrict (algebraMap ℚ F) = w.restrict (algebraMap ℚ F) := by
    rw [v.restrict_rat, w.restrict_rat, h]
  obtain ⟨σ, rfl⟩ := FinPlace.exists_smul_eq he
  rw [← (MulAut.conj σ).toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [FinPlace.inertiaNum, FinPlace.inertiaNum, h]
  rw [show (MulAut.conj σ).toEquiv g = σ * g * σ⁻¹ from rfl, v.displacement_smul]

lemma toll_eq (v : FinPlace F) :
    F.toll v.p = ∑ g : F.G, v.inertiaNum g :=
  sum_eq F v _ (FinPlace.p_surjective (K := F) v.p).choose_spec.symm

lemma sum_contact (v : FinPlace F) :
    ∑ g : F.G, v.contact g = logPrime v.p * F.toll v.p := by
  simp_rw [toll_eq F v, FinPlace.contact_eq, Finset.mul_sum]

lemma toll_zero_of_ramIdx (v : FinPlace F) (hv : v.ramIdx ℚ = 1) :
    F.toll v.p = 0 := by
  have hp : 0 < logPrime v.p := Real.log_pos (by exact_mod_cast v.p.prop.one_lt)
  rw [← mul_eq_zero_iff_left hp.ne', ← sum_contact F v]
  refine Finset.sum_eq_zero fun g _ => ?_
  obtain rfl | hn := eq_or_ne g 1
  · exact v.contact_one
  apply v.contact_eq_zero
  rw [← v.card_inertia ℚ, Subgroup.card_eq_one] at hv
  rwa [hv, Subgroup.mem_bot]

lemma toll_unram (v : FinPlace ℚ) (h : v.Unram F) : F.toll v.p = 0 := by
  obtain ⟨w, rfl⟩ := FinPlace.restrict_surjective (algebraMap ℚ F) v
  rw [FinPlace.p_restrict]
  exact F.toll_zero_of_ramIdx w (h w rfl)

lemma eventually_toll : ∀ᶠ p in cofinite, F.toll p = 0 := by
  rw [eventually_cofinite]
  apply ((eventually_cofinite.mp (FinPlace.eventually_ramIdx ℚ F)).image FinPlace.p).subset
  intro p hp
  obtain ⟨w, rfl⟩ := FinPlace.p_surjective (K := F) p
  exact ⟨w, fun h => hp (F.toll_zero_of_ramIdx w h), rfl⟩

end OAI.NumberTheory.Langlands.GField
