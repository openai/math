module

public import OAI.NumberTheory.Langlands.Search.LiftApi
import OAI.NumberTheory.Langlands.Search.IsTupleLift.LiftGrid
import OAI.NumberTheory.Langlands.Search.LiftPair

/-! Closure of the `LiftResults` block. Use the tuple results with one factor. -/

namespace OAI.NumberTheory.Langlands.Search

public theorem liftResults : LiftResults where
  props h := {
    l2 := h.l2
    zero := h.zero
    add := h.add
    scale := h.scale
    cogrid := fun {_} _ {F} f g =>
      h.single.cogrid (F := fun j _ => F j) (fun j _ => f j) (fun _ => g)
    joint := fun {_ _} _ _ {F} f =>
      h.single.joint (F := fun j _ => F j) (fun j _ => f j)
    pair_joint := by
      intro F G f g
      rw [← Score.law_pairGrid]
      rename_i H
      obtain ⟨E,e⟩ := h.single.space ((H F).pairGrid (H G))
      exact ⟨E, e (F := fun _ => F) (fun _ => f) (Score.realizes_fst ..),
        e (F := fun _ => G) (fun _ => g) (Score.realizes_snd ..)⟩ }

end OAI.NumberTheory.Langlands.Search
