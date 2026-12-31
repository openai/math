module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Local Schwartz–Bruhat functions

We use a single predicate `IsLocalSB` for both cases, mentioning just addition
and topology (so in particular avoiding instance choices on matrices).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped SchwartzMap

/-- Local Schwartz–Bruhat. This predicate is intended for either a totally disconnected
locally compact additive group or a finite-dimensional real vector space. Do *not* use
it e.g. for the full adeles. -/
def IsLocalSB {G : Type*} [AddCommGroup G] [TopologicalSpace G] (f : G → ℂ) : Prop :=
  (IsLocallyConstant f ∧ HasCompactSupport f) ∨
  ∃ (n : ℕ) (e : G ≃ₜ+ (Fin n → ℝ)) (g : 𝓢(Fin n → ℝ, ℂ)), f = g ∘ e

namespace IsLocalSB

variable {G H : Type*} [AddCommGroup G] [TopologicalSpace G] [AddCommGroup H]
  [TopologicalSpace H] {f : G → ℂ}

theorem continuous (hf : IsLocalSB f) : Continuous f := by
  rcases hf with ⟨h, _⟩ | ⟨_, e, g, rfl⟩
  · exact h.continuous
  · exact g.continuous.comp e.continuous

theorem comp (hf : IsLocalSB f) (e : H ≃ₜ+ G) : IsLocalSB (f ∘ e) := by
  rcases hf with ⟨h, h'⟩ | ⟨n, d, g, rfl⟩
  · exact .inl ⟨h.comp_continuous e.continuous, h'.comp_homeomorph e.toHomeomorph⟩
  · exact .inr ⟨n, e.trans d, g, rfl⟩

theorem comp_iff (e : H ≃ₜ+ G) : IsLocalSB (f ∘ e) ↔ IsLocalSB f :=
  ⟨fun h => by simpa [Function.comp_def] using h.comp e.symm, fun h => h.comp e⟩

end IsLocalSB

theorem isLocalSB_iff_of_totallyDisconnected {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [TotallyDisconnectedSpace G] {f : G → ℂ} :
    IsLocalSB f ↔ IsLocallyConstant f ∧ HasCompactSupport f := by
  refine ⟨?_, Or.inl⟩
  rintro (h | ⟨_, e, _⟩)
  · exact h
  · have h := (isPreconnected_range e.symm.continuous).subsingleton
    have : Subsingleton G := ⟨fun x y => h (e.symm.surjective x) (e.symm.surjective y)⟩
    exact ⟨.of_discrete f, .of_compactSpace f⟩

theorem isLocalSB_iff_of_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℂ} :
    IsLocalSB f ↔ ∃ g : 𝓢(E, ℂ), ⇑g = f := by
  constructor
  · rintro (⟨h, hc⟩ | ⟨n, e, g, rfl⟩)
    · have hf : f = fun _ => f 0 := funext fun x => h.apply_eq_of_preconnectedSpace x _
      exact ⟨hc.toSchwartzMap (hf ▸ contDiff_const), rfl⟩
    · let l : E ≃L[ℝ] (Fin n → ℝ) :=
        { e with map_smul' := map_real_smul e.toAddEquiv e.continuous }
      exact ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ l g, rfl⟩
  · rintro ⟨g, rfl⟩
    let l := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
    right
    refine ⟨_, l.toContinuousAddEquiv, SchwartzMap.compCLMOfContinuousLinearEquiv ℝ l.symm g, ?_⟩
    ext x
    simp

end OAI.NumberTheory.Langlands
end
