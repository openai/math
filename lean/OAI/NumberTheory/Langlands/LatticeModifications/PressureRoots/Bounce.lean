module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Sonata
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Snap

/-! Joint consistency under change of bank. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
open Filter Campaign Wall

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes}

public theorem bounce (l : S.Scope p) : ReturnLaw l := by
  intro I U y r a hr B _ _ g G u d
  let w := post G r.v u
  filter_upwards [
    (G.watcher r.v).snap G.views hr.v hr.legal (G.sees _) d,
    w.back_cross (G.viewsAt u) hr.v (G.seesAt ..) d] with i hi hback x
  obtain ⟨y', eq, synch⟩ := hi x
  refine ⟨G.sites (by exact le_rfl) y', ?_, ?_⟩
  · rw [G.strings_sites]
    exact eq
  rw [G.strings_sites]
  have k : Scene.CrossNear (.const d)
      ((G.seesAt u _).strings (G.viewsAt u).mem y') (w.strings (G.viewsAt u) i x) := by
    apply Watcher.crossNear_of_synch (G.seesAt ..) (w.sees i)
    intro b
    erw [Watcher.strings, Viewlet.Sees.atSlot_strings, Viewlet.Sees.atSlot_strings]
    exact synch _ _
  exact (k.trans (hback x)).near

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
