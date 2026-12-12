module

public import OAI.Yamabe.TorusCap.Slope.SlopeFacts

/-!
A sequential criterion for estimates uniform in the labels of a finite set of slopes.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.Localization.Seam.SeamRestriction

open Filter Topology Monopole TorusCap

/-- A sequential criterion at each label gives a common threshold over a finite set of slopes. -/
theorem reduce {X Y : Type} {S : Set Slope} (hS : S.Finite)
    (P : Slope → TorusAngles → ℝ → X → Y → Prop)
    (Q : Slope → TorusAngles → X → Y → Prop)
    (h : ∀ (p : Slope), ∀ t ∈ p.labels, ∀ (l : Ultrafilter ℕ)
      (δ : ℕ → ℝ) (x : ℕ → X) (y : ℕ → Y), Tendsto δ l (𝓝 0) →
      (∀ i, P p t (δ i) (x i) (y i)) →
        ∀ᶠ i in (l : Filter ℕ), Q p t (x i) (y i)) :
    ∃ δ > 0, ∀ p ∈ S, ∀ t ∈ p.labels, ∀ x y, P p t δ x y → Q p t x y := by
  apply Eventually.exists (f := 𝓝[>] (0 : ℝ))
  refine (eventually_mem_nhdsWithin).and ?_
  refine hS.eventually_all.mpr fun p _ => p.finite_labels.eventually_all.mpr fun t ht => ?_
  by_contra H
  obtain ⟨δ, hδ, hbad⟩ := (frequently_iff_seq_forall (l := 𝓝[>] (0 : ℝ))).mp (not_eventually.mp H)
  push Not at hbad
  choose x y hp hq using hbad
  obtain ⟨i, hi⟩ := (h p t ht (Ultrafilter.of atTop) δ x y
    ((hδ.mono_left (Ultrafilter.of_le _)).mono_right nhdsWithin_le_nhds) hp).exists
  exact hq i hi

end Yamabe.Localization.Seam.SeamRestriction

end

end

end OAI
