module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Order.Filter.CountableInter
public import Mathlib.Order.Filter.CountablyGenerated
import OAI.NumberTheory.Langlands.UFrame.Saturation
import Mathlib.Order.Interval.Finset.Nat

/-!
# Slow refinement filter

At a countably incomplete frame, "sufficiently slowly" means there is
a cap (an integer-valued sequence tending to infinity) such that every
refinement (sequence tending to infinity no faster than the cap) works.

This gives a filter with the countable intersection property, by
saturation. The filter is useful when setting up countably many local
tests for refining grids.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.UFrame

open Set Filter
variable {I : Type*} (U : UFrame I) [U.CI]

theorem exists_slower {α : Type*} [Countable α] (f : α → I → ℕ)
    (h : ∀ a, Tendsto (f a) U.f atTop) :
    ∃ g, Tendsto g U.f atTop ∧ ∀ a, g ≤ᶠ[U.f] f a := by
  classical
  cases isEmpty_or_nonempty α
  · obtain ⟨g, hg⟩ := CI.exists_tendsto U
    exact ⟨g, hg, fun a => isEmptyElim a⟩
  obtain ⟨b, hb⟩ := exists_surjective_nat α
  have ok (n : ℕ) : ∀ᶠ i in U.f, ∀ l ≤ n, n ≤ f (b l) i :=
    (eventually_all_finite (Set.finite_Iic n)).mpr fun _ _ =>
      tendsto_atTop.mp (h _) n
  obtain ⟨g, hg, hg'⟩ := U.diagonal ok
  refine ⟨g, hg, fun a => ?_⟩
  obtain ⟨l, rfl⟩ := hb a
  exact (hg'.and (tendsto_atTop.mp hg l)).mono fun i hi => hi.1 _ le_rfl _ hi.2

/-- The filter of sufficiently slow refinements. -/
def slow : Filter (I → ℕ) := Filter.ofCountableInter
  { S | ∃ e, Tendsto e U.f atTop ∧
      ∀ k, Tendsto k U.f atTop → k ≤ᶠ[U.f] e → k ∈ S }
  (by
    intro S hS each
    have := hS.to_subtype
    have aux (s : S) := each s.property
    simp only [Set.mem_ofPred_eq] at aux
    choose e he ok using aux
    obtain ⟨g, hg, cap⟩ := U.exists_slower e he
    exact ⟨g, hg, fun k hk le s hs => ok ⟨s,hs⟩ k hk (le.trans (cap _))⟩)
  (by
    rintro s t ⟨e,h,ok⟩ hst
    exact ⟨e, h, fun k hk le => hst (ok k hk le)⟩)

instance : CountableInterFilter U.slow := Filter.countableInter_ofCountableInter ..

theorem eventually_slow {P : (I → ℕ) → Prop} :
    (∀ᶠ k in U.slow, P k) ↔
      ∃ e, Tendsto e U.f atTop ∧ ∀ k, Tendsto k U.f atTop → k ≤ᶠ[U.f] e → P k :=
  Iff.rfl

instance : U.slow.NeBot := by
  rw [Filter.neBot_iff, Ne, ← empty_mem_iff_bot]
  rintro ⟨e,h,ok⟩
  exact ok e h EventuallyLE.rfl

theorem grow_slow : ∀ᶠ k in U.slow, Tendsto k U.f atTop := by
  obtain ⟨e,h⟩ := CI.exists_tendsto U
  exact ⟨e, h, fun _ hk _ => hk⟩

theorem slower {e : I → ℕ} (he : Tendsto e U.f atTop) : ∀ᶠ k in U.slow, k ≤ᶠ[U.f] e :=
  ⟨e, he, fun _ _ => id⟩

/-- Pointwise tests holding for every sufficiently large fixed refinement
hold also on slow (variable) refinements. -/
theorem test_slow {P : ℕ → I → Prop}
    (h : ∀ᶠ n in atTop, ∀ᶠ i in U.f, P n i) :
    ∀ᶠ k in U.slow, ∀ᶠ i in U.f, P (k i) i := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 h
  have aux (n : ℕ) : ∀ᶠ i in U.f, a ≤ n → P n i :=
    eventually_all.2 (ha n)
  obtain ⟨g, hg, h⟩ := U.diagonal aux
  filter_upwards [U.grow_slow, U.slower hg] with k hk hkg
  filter_upwards [h, hkg, tendsto_atTop.mp hk a] with i hi le ge
  exact hi _ le ge

variable {A : I → Type*} [∀ i, Nonempty (A i)]
  (P : ℕ → ∀ i, A i → Prop)

/-- As above, for universal quantification subject to a pointwise hypothesis. -/
theorem forall_slow {Q : ℕ → ∀ i, A i → Prop}
    (h : ∀ᶠ n in atTop, ∀ a : ∀ i, A i, (∀ᶠ i in U.f, P n i (a i)) →
      ∀ᶠ i in U.f, Q n i (a i)) :
    ∀ᶠ k in U.slow, ∀ a : ∀ i, A i, (∀ᶠ i in U.f, P (k i) i (a i)) →
      ∀ᶠ i in U.f, Q (k i) i (a i) := by
  have h' : ∀ᶠ n in atTop, ∀ᶠ i in U.f, ∀ a, P n i a → Q n i a :=
    h.mono fun n hn => U.eventually_forall.2 fun a => Ultrafilter.eventually_imp.2 (hn a)
  filter_upwards [U.test_slow h'] with k hk a ha
  exact (hk.and ha).mono fun i hi => hi.1 _ hi.2

variable {X : Type*} {f : Filter X} [f.IsCountablyGenerated]

/-- Slow refinements preserve convergence, for sequences subject
to a pointwise hypothesis. -/
theorem tendsto_slow (r : ℕ → ∀ i, A i → X)
    (h : ∀ᶠ n in atTop, ∀ a : ∀ i, A i, (∀ᶠ i in U.f, P n i (a i)) →
      Tendsto (fun i => r n i (a i)) U.f f) :
    ∀ᶠ k in U.slow, ∀ a : ∀ i, A i, (∀ᶠ i in U.f, P (k i) i (a i)) →
      Tendsto (fun i => r (k i) i (a i)) U.f f := by
  obtain ⟨b, hb⟩ := f.exists_antitone_basis
  have hall : ∀ᶠ k in U.slow, ∀ t, ∀ a : ∀ i, A i, (∀ᶠ i in U.f, P (k i) i (a i)) →
      ∀ᶠ i in U.f, r (k i) i (a i) ∈ b t := eventually_countable_forall.2 fun t =>
    U.forall_slow P (Q := fun n i a => r n i a ∈ b t)
      (h.mono fun n hn a ha => hb.tendsto_right_iff.mp (hn a ha) t trivial)
  exact hall.mono fun _ hk a ha => hb.tendsto_right_iff.mpr fun t _ => hk t a ha

end OAI.NumberTheory.Langlands.UFrame
