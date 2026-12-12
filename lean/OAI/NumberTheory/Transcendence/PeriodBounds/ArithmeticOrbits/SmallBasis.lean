module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.SmallHeight
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Basis characterization -/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

noncomputable section

open Filter Matrix

public section

variable {Ω I : Type*} {l : Filter Ω} {k : Ω → ℝ}

/-- Basis formulation. -/
lemma subpowerHeightSpace_basis_iff (hk : Tendsto k l atTop) [Fintype I] (U : Ω → Submodule ℚ (I → ℚ)) :
    SubpowerHeightSpace l k U ↔ ∃ b : Ω → Set (I → ℚ),
      (∀ n, LinearIndependent ℚ ((↑) : b n → (I → ℚ)) ∧ Submodule.span ℚ (b n) = U n) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ x ∈ b n, ∀ i, qh (x i) ≤ k n ^ ε := by
  classical
  constructor
  · rintro ⟨M,h,e⟩
    let s (n) := if (M n).mulVecLin.range = U n then Set.range (M n).col else ↑(U n)
    choose b hb eb li using fun n => exists_linearIndependent ℚ (s n)
    refine ⟨b, fun n => ⟨li n, ?_⟩, fun ε hε => ?_⟩
    · rw [eb]
      unfold s
      split
      · rwa [← range_mulVecLin]
      · exact Submodule.span_eq _
    · filter_upwards [e, eventually_all.mpr fun i =>
        eventually_all.mpr fun j => h i j ε hε] with n en hn x hx i
      have := hb n hx
      unfold s at this; rw [ite_eq_left en] at this
      obtain ⟨j,rfl⟩ := this
      exact hn i j
  · rintro ⟨b,h,q⟩
    have := fun n => (h n).1.finite
    let := fun n => Fintype.ofFinite (b n)
    have emb (n) := Function.Embedding.nonempty_of_card_le
      (((h n).1.fintype_card_le_finrank).trans (Module.finrank_pi _).le)
    let p (n) := (emb n).some
    let g (n) := Function.extend (p n) Subtype.val 0
    have e (n x) : g n (p n x) = x := (p n).injective.extend_apply ..
    have u (n j) : g n j ∈ b n ∨ g n j = 0 := by
      by_cases v : j ∈ Set.range (p n)
      · obtain ⟨x,rfl⟩ := v; rw [e]; exact .inl x.prop
      · exact .inr (Function.extend_apply' _ _ _ v)
    refine ⟨(fun n => of fun i j => g n j i), fun i j ε hε => ?_, Eventually.of_forall fun n => ?_⟩
    · have z : ∀ᶠ n in l, qh 0 ≤ k n ^ ε :=
        ((tendsto_rpow_atTop hε).comp hk).eventually (eventually_ge_atTop _)
      filter_upwards [q ε hε, z] with n a z
      change qh (g n j i) ≤ _
      rcases u n j with t | t
      · exact a _ t _
      · rw [t]; exact z
    · rw [range_mulVecLin, ← (h n).2]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨j,rfl⟩
        change g n j ∈ Submodule.span ℚ _
        rcases u n j with t | t
        · exact Submodule.subset_span t
        · rw [t]; exact Submodule.zero_mem _
      · exact Submodule.span_mono fun x hx => ⟨_, e n ⟨x,hx⟩⟩

end
end
end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
