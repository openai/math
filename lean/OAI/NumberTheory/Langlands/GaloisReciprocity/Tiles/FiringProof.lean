module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pressure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing.Detach
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing.Cast

/-!
# Pressure engine theorem

Sampling plus the laws of a mill suffice. For a cheap recipe with
many groups, the response can always be chosen internal. It satisfies
all pressure inequalities exactly modulo negligible errors, as well
as the additional mismatch and cost controls for the relay argument.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Logic.Langlands.Pulse Firing

private theorem steam [Scope] [Clock] {L : ∀ [Tick], Mill}
    {A : ∀ [Tick], Alphabet} {r : ∀ [Tick], Recipe L A}
    {d : ∀ [Tick], (plan r).Draw} (h : Success d) :
    Steam r d.y where
  tame := h.tame
  fits := h.fits
  fee := h.fee
  cross := h.cross
  self := h.self_bound
  test := h.test
  slack := h.slack
  port := h.port
  send := by
    intro B p t c bench P fast y cheap
    exact h.send (show Sightline r t c P from ⟨h.toSetup,bench,fast⟩) p cheap
  mismatch := h.mismatch

public theorem pressure : Pressure := by
  intro _ _ L w
  refine ⟨answer L,w,?_⟩
  intro A r h
  exact steam (Setup.first (show Setup r from ⟨h,w⟩))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
