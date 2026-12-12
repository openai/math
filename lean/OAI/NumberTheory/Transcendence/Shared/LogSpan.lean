module

public import OAI.NumberTheory.Transcendence.Shared.PrimeLogs

/-! Spanning logarithms by independent families including the Tate period. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence

open IntermediateField Set



/-- Basis of logSpace with first element τ. -/
theorem exists_logBasis :
    ∃ (ι : Type) (_ : Nonempty ι) (x : Option ι → ℂ), x none = tatePeriod ∧
      LinearIndependent ℚ x ∧ Submodule.span ℚ (range x) = logSpace := by
  classical
  let v : Option Nat.Primes → ℂ := fun i => i.elim tatePeriod primeLog
  have hi : LinearIndependent ℚ v := linearIndependent_tatePeriod_primeLog
  have hv : range v ⊆ logSpace := by
    rintro _ ⟨(_|p),rfl⟩
    · exact two_pi_I_mem_logSpace
    · exact primeLog_mem_logSpace _
  have h := hi.linearIndepOn_id
  let u := h.extend hv
  let g : Option Nat.Primes → u := fun i => ⟨v i,h.subset_extend hv (mem_range_self _)⟩
  let e := Equiv.optionSubtypeNe (g none)
  have hu : LinearIndependent ℚ (Subtype.val : u → ℂ) := h.linearIndepOn_extend hv
  refine ⟨_,?_,Subtype.val ∘ e,rfl,hu.comp _ e.injective,?_⟩
  · refine ⟨g (some ⟨2,Nat.prime_two⟩),fun he => ?_⟩
    have hg : Function.Injective g := fun _ _ he' => hi.injective (congrArg Subtype.val he')
    cases hg he
  · rw [e.surjective.range_comp, Subtype.range_val]
    exact (h.span_extend_eq_span hv).trans (Submodule.span_eq _)


variable {s : Set ℂ}

/-- Spanning sets generate the log field. -/
theorem logField_eq_adjoin (h : Submodule.span ℚ s = logSpace) :
    logField = adjoin qbar s := by
  apply le_antisymm
  · apply logField_le.mpr
    have hle : logSpace ≤ ((adjoin qbar s).restrictScalars ℚ).toSubmodule := by
      rw [← h, Submodule.span_le]
      exact subset_adjoin qbar s
    exact fun _ hz => hle hz
  · refine adjoin_le_iff.mpr fun z hz => mem_logField ?_
    show z ∈ logSpace
    rw [← h]
    exact Submodule.subset_span hz

end OAI.NumberTheory.Transcendence
