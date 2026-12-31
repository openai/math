module

public import OAI.NumberTheory.Langlands.UFrame.Branch.Loom

/-!
# Replaying a far appointment at every index
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame.Branch

open Filter
set_option autoImplicit false

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  (b : U.Branch V) (w : J → ℝ)

abbrev weftWidth (a : I) := w ∘ b.warpBase ∘ fun (x : Σ _ : I, J) ↦ ⟨a, x⟩

structure Replay (r : I → I) : Prop where
  eq : ∀ᶠ a in U.f, r a = a
  far (a) : (b.weft (r a)).Far (b.weftWidth w (r a))

lemma Far.exists_replay {b : U.Branch V} {w} (f : b.Far w) : ∃ r, b.Replay w r := by
  classical
  let P := fun a ↦ (b.weft a).Far (b.weftWidth w a)
  have h : ∀ᶠ a in U.f, P a := f.viewReplay
  obtain ⟨i, hi⟩ := h.exists
  refine ⟨fun a ↦ if P a then a else i, h.mono fun _ ha ↦ ite_eq_left ha, fun a ↦ ?_⟩
  change P (if P a then a else i)
  split <;> assumption

end OAI.NumberTheory.Langlands.UFrame.Branch
