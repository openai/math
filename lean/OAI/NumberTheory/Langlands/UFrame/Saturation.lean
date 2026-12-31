module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Slow diagonalization
-/

public section

namespace OAI.NumberTheory.Langlands.UFrame

open Filter

variable {I : Type*} (U : UFrame I) [U.CI]

theorem diagonal {P : ℕ → I → Prop} (h : ∀ n, ∀ᶠ i in U.f, P n i) :
    ∃ f, Tendsto f U.f atTop ∧ ∀ᶠ i in U.f, ∀ n ≤ f i, P n i := by
  classical
  obtain ⟨g, hg⟩ := CI.exists_tendsto U
  let Q := fun i k => ∀ n ≤ k, P n i
  have hQ (k) : ∀ᶠ i in U.f, Q i k :=
    (eventually_all_finite (Set.finite_Iic k)).mpr (fun n _ => h n)
  refine ⟨fun i => Nat.findGreatest (Q i) (g i), tendsto_atTop.mpr ?_, ?_⟩
  · intro b
    filter_upwards [hQ b, tendsto_atTop.mp hg b] with i hi h'i
    exact Nat.le_findGreatest h'i hi
  · filter_upwards [hQ 0] with i hi
    exact Nat.findGreatest_spec (Nat.zero_le (g i)) hi

variable {X : I → Type*} [∀ i, Nonempty (X i)]

theorem saturation_nat {P : ∀ i, ℕ → X i → Prop}
    (h : ∀ n, ∀ᶠ i in U.f, ∃ x, ∀ k < n, P i k x) :
    ∃ x : ∀ i, X i, ∀ k, ∀ᶠ i in U.f, P i k (x i) := by
  obtain ⟨f, hf, hf'⟩ := U.diagonal h
  obtain ⟨x, hx⟩ := U.eventually_exists.mp (hf'.mono fun _ h' => h' _ le_rfl)
  exact ⟨x, fun k => (hx.and (tendsto_atTop.mp hf (k+1))).mono fun _ ⟨h₁, h₂⟩ => h₁ k h₂⟩

theorem saturation {K : Type*} [Countable K] {P : ∀ i, K → X i → Prop}
    (h : ∀ s : Finset K, ∀ᶠ i in U.f, ∃ x, ∀ k ∈ s, P i k x) :
    ∃ x : ∀ i, X i, ∀ k, ∀ᶠ i in U.f, P i k (x i) := by
  classical
  cases isEmpty_or_nonempty K
  · exact ⟨Classical.ofNonempty, isEmptyElim⟩
  obtain ⟨e, he⟩ := exists_surjective_nat K
  obtain ⟨x, hx⟩ := U.saturation_nat (P := fun i k => P i (e k)) (fun n => by
    filter_upwards [h ((Finset.range n).image e)] with i hi
    obtain ⟨x, hx⟩ := hi
    exact ⟨x, fun k hk => hx _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk))⟩)
  refine ⟨x, fun k => ?_⟩
  obtain ⟨n, rfl⟩ := he k
  exact hx n

end OAI.NumberTheory.Langlands.UFrame
