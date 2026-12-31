module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Fief
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Load

/-!
# Glyphs use only the subface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH

open Filter Supply PIT

/-- On a load at f (in particular on any tier), the glyph is
a tray word using only colors from f.
So any plan synchronization on these words applies. -/
theorem Load.readable {I : Type} {U : UFrame I} {d : Deck U} {f x A}
    (h : Load d f x A) (v : d.Valid) :
    ∀ᶠ i in U.f, glyph d A i ⊆ (d.tray i).sigils ∧
      (glyph d A i).forget.face ⊆ f := by
  filter_upwards [h.allowed.valid, h.receipts v] with i a receipt
  constructor
  · exact Badges.withZoom_mono ((v.tray_names i).base_sub a)
  · rw [receipt.cash, Badges.forget_withZoom]
    exact receipt.on.face

end OAI.NumberTheory.Langlands.LatticeModifications.KH
