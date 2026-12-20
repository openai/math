module

public import OAI.NumberTheory.ShaAV.Twist.Ram
public import OAI.NumberTheory.ShaAV.Twist.Cost
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Splitting fields

Under the good inertia criterion at almost all primes, the twisted zero
is defined over a field of controlled cost. Hermite then lets us choose
a single field for all twists at a fixed torsion level.

Adapted from `ShaFiniteness.Descent.Bounded`.
-/

@[expose] public section
noncomputable section
namespace SAV

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness Module Real Filter

open NumberField in
private lemma finite_cost (d c : ℝ) :
    {K : Amb | ∃ _ : NumberField K, log (finrank ℚ K) ≤ d ∧ adelicCost K ≤ c}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp (|c| * exp d))
  apply ((finite_of_discr_bdd ℂ N).image Subtype.val).subset
  rintro K ⟨_, hd, hc⟩
  have hp : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr finrank_pos
  have hr : rdLog K ≤ |c| :=
    (le_add_of_nonneg_left (by positivity)).trans (hc.trans (le_abs_self _))
  have hlog : log |(discr K : ℝ)| ≤ |c| * exp d :=
    ((div_le_iff₀ hp).mp hr).trans
      (mul_le_mul_of_nonneg_left ((log_le_iff_le_exp hp).mp hd) (abs_nonneg _))
  rw [log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero _)))] at hlog
  have : |discr K| ≤ N := by exact_mod_cast hlog.trans hN.le
  exact ⟨⟨K,inferInstance⟩,this,rfl⟩

lemma exists_container (d c : ℝ) :
    ∃ L : Amb, NumberField L ∧ ∀ K : Amb, [NumberField K] →
      log (finrank ℚ K) ≤ d → adelicCost K ≤ c → K ≤ L := by
  let s := {K : Amb | ∃ _ : NumberField K, log (finrank ℚ K) ≤ d ∧ adelicCost K ≤ c}
  have : Finite s := finite_cost d c
  have : ∀ k : s, NumberField k.val := fun k => by
    obtain ⟨h, _⟩ := k.property
    exact h
  exact ⟨⨆ k : s, k.val, inferInstance, fun K _ hd hc =>
    le_iSup (fun k : s => k.val) ⟨K, inferInstance, hd, hc⟩⟩

namespace GAction

variable {F : Amb} {X : Type*} [AddCommGroup X]

def CheapSplit (A : GAction F X) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m → ∀ T : Twist A, T.Killed m →
    ∃ (K : Amb) (_ : NumberField K), F ≤ K ∧ T.Defined K 0 ∧
      log (finrank ℚ K) ≤ C * (1 + log m) ∧ adelicCost K ≤ C * (1 + log m)^2

variable {A : GAction F X}

theorem CheapSplit.levelFinite (h : A.CheapSplit) : A.LevelFinite := by
  obtain ⟨C, _, split⟩ := h
  intro m pos
  obtain ⟨L, _, hL⟩ := exists_container (C * (1 + log m)) (C * (1 + log m)^2)
  refine ⟨L, inferInstance, fun T k => ?_⟩
  obtain ⟨K, _, _, hK, hd, hc⟩ := split m pos T k
  exact hK.mono (hL K hd hc)

theorem cheapSplit [NumberField F] (r : A.Regular) (d : ℕ)
    (hcard : ∀ m : ℕ, 0 < m → {t : X | m • t = 0}.ncard = m^d)
    (good : ∀ᶠ p in cofinite, A.InertiaGood p) : A.CheapSplit := by
  have hfin : {p | ¬ A.InertiaGood p}.Finite := good
  obtain ⟨C, hC, cost⟩ := cost_of_controlled hfin.toFinset d F
  refine ⟨C, hC, fun m pos T k => ?_⟩
  obtain ⟨K, _, hFK, hd, hK, he⟩ := T.exists_division_field r le_rfl pos 0
    (fun g _ => by rw [sub_zero]; exact k g)
  rw [hcard m pos] at hd
  exact ⟨K, inferInstance, hFK, hK, cost m pos K hFK hd (fun p hp prime e =>
    (he p (by_contra fun h => hp (hfin.mem_toFinset.mpr h)) prime e).le)⟩

end GAction
end SAV
