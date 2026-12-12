module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.Straight
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.KZ

/-!
# The straight path in the thrice punctured line
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open Curves Curves.Tangent

def associator : Words ℂ Bool :=
  straight (liPole 1)

theorem clear_one : Clear (liPole 1) := liPole_clear _ (by simp)

theorem associator_traverse : IsTraverse (liPole 1) (0, 1) (1, -1) associator :=
  traverse_straight clear_one

theorem associator_kz : IsKZ associator := by
  let p := liPole (1 : ℂˣ)
  refine ⟨associator_traverse.shuffle,
    fun b => straight_letter clear_one b (by cases b <;> simp), ?_,
    ?_⟩
  · intro w
    change straight p w = (-1)^_ * straight p _
    have h : ∀ i, p i = 1 - p (!i) := by intro i; cases i <;> simp [p]
    calc
      _ = (Series.antipode (Series.relabel Bool.not (straight p))) w := by rw [← straight_dual clear_one _ h]
      _ = _ := by simp [dual]
  · refine ⟨fun w t => forward p t w,
      (fun ht => (traverse_forward clear_one ht).aug), ?_, ?_, forward_reg clear_one⟩
    · intro b w t ht
      have : p b = if b then 1 else 0 := by cases b <;> simp [p]
      rw [← this]
      exact forward_deriv_cons clear_one ht b w
    · intro w hw
      exact forward_tendsto_zero p w true (by grind) (by simp [p])

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
