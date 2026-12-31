module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Wired
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Rect
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Swap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.FrameScreen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Interchange

/-!
# Compatibility of compression hypotheses with stability laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires

open Shadow
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {P : Pool W.Live} {d : Model k P} {F : W.Frame d}

theorem Frame.rect_of_stable (h : F.screen.Stable) : F.Rect :=
  fun u v c => h.rect u v c.i c.p

theorem Frame.rotates_of_stable (h : F.screen.Stable) : F.Rotates where
  assoc u v w a b c d f := h.reorder (.symm (.assoc u v w a b c d)) f
  braid u v w a b c d f :=
    h.reorder (.symm (.pair b d (.braid u v a c) (.refl w))) f

theorem clearRoom (W : Wires A k) [W.Interchange] : W.ClearRoom := by
  intro X Y h
  obtain ⟨S, i, p, hs, hi, hp, he⟩ := Interchange.compare_size h
  exact ⟨⟨S, hs⟩, ⟨i, p, he⟩, hi, hp⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires

