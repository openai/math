module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
import OAI.NumberTheory.Langlands.UFrame.Diagonal

/-!
# Countably tested conditions

A condition on raw sequences is *countably tested* if it is the conjunction
of countably many pointwise eventually conditions. Typical example:
an equality verified by vanishing of a real-valued error in the limit.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.UFrame

open Filter

variable {I : Type*} (U : UFrame I) {X : I → Type*}

/-- Condition on raw sequences tested by countably many pointwise conditions. -/
def CTest (p : (∀ i, X i) → Prop) : Prop :=
  ∃ q : ℕ → ∀ i, X i → Prop, ∀ x, p x ↔ ∀ n, ∀ᶠ i in U.f, q n i (x i)

theorem CTest.and {U : UFrame I} {p p' : (∀ i, X i) → Prop} (h : U.CTest p) (h' : U.CTest p') :
    U.CTest (fun x => p x ∧ p' x) := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨q',hq'⟩ := h'
  exact ⟨fun n i a => q n i a ∧ q' n i a, fun x => by
    simp only [hq, hq', eventually_and, forall_and]⟩

theorem CTest.of_tendsto {Y : Type*} {l : Filter Y} [l.IsCountablyGenerated]
    (e : ∀ i, X i → Y) {p : (∀ i, X i) → Prop}
    (h : ∀ x, p x ↔ Tendsto (fun i => e i (x i)) U.f l) :
    U.CTest p := by
  obtain ⟨s,hs⟩ := l.exists_antitone_basis
  exact ⟨fun n i a => e i a ∈ s n, fun x => by
    simp only [h, hs.toHasBasis.tendsto_right_iff, forall_const]⟩

theorem ctest_diagonal [U.CI] {J K : Type*} [Countable K] (F : Filter J) [F.NeBot]
    {p : K → (∀ i, X i) → Prop}
    (h : ∀ k, U.CTest (p k))
    (x : J → ∀ i, X i)
    (hx : ∀ k, ∀ᶠ j in F, p k (x j)) :
    ∃ y, ∀ k, p k y := by
  choose q hq using h
  obtain ⟨f,hf⟩ := U.diagonal_countable F (fun k : K × ℕ => fun j i => q k.1 k.2 i (x j i))
    (fun k => (hx k.1).mono fun j hj => (hq _ _).mp hj k.2)
  exact ⟨fun i => x (f i) i, fun k => (hq _ _).mpr fun n => hf (k,n)⟩

theorem eventually_omega_of_not_ci (hn : ¬U.CI)
    {p : ℕ → I → Prop} (h : ∀ n, ∀ᶠ i in U.f, p n i) :
    ∀ᶠ i in U.f, ∀ n, p n i := by
  by_contra hx
  rw [← Ultrafilter.eventually_not] at hx
  simp only [not_forall] at hx
  obtain ⟨n,hn'⟩ := U.eventually_exists.mp hx
  refine hn ⟨n, tendsto_atTop.mpr fun m => ?_⟩
  have hall : ∀ᶠ i in U.f, ∀ k ∈ Set.Iio m, p k i :=
    (eventually_all_finite (Set.finite_Iio m)).mpr fun k _ => h k
  filter_upwards [hall, hn'] with i hi hni
  exact le_of_not_gt fun hlt => hni (hi _ hlt)

end OAI.NumberTheory.Langlands.UFrame
