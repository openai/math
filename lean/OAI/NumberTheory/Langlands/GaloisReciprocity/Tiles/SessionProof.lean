module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Session
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Assets
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Hearth
import OAI.NumberTheory.Langlands.FinLaw.Entropy

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands

open Logic.Langlands.Pulse

theorem projectionBound : ProjectionBound where
  fst p f := p.entropy_comp_le f Prod.fst

private theorem wide_nib [Scope] [Clock] : Wide nib := by
  have h : 0 < glim nib := by pulse; exact nib_pos
  exact ⟨h, not_moderate.mp ((negligible_inv h.ne').mp negligible_nib_inv)⟩

theorem sessionKit : SessionKit where
  reduce := by
    intro _ _ _ _ w X hx
    apply preserve_reduce (works_slot w)
    pulse [w,hx] with w e
    exact (w.sound.slot_rank _).mp e
  clip := by
    intro _ _ S C h A x hp ht
    classical
    let a : ∀ [Tick], EN.State C.G A := fun [Tick] =>
      if e : Placed C x then e.choose else 0
    have m : Hazy (C.embed a) x := by
      apply hazy_of_eq; pulse [hp] with e
      simp [a,e, e.choose_spec]
    exact ((mild_embed h (m.tame ht)).congr m).clip wide_nib

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
