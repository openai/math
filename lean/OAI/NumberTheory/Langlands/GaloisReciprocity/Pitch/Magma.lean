module
public import OAI.NumberTheory.Langlands.UFrame.Strong
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Reading
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Stub

/-!
# Magma interface

Given a predicate on frames (degree/cost, here: Bake),
a class of geometries which in addition admit shared
price and aperture comparisons.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

abbrev Payload := ∀ {I : Type} {U : UFrame I},
  Frame U → ∀ (g : I → Geo), (∀ i, Skyview (g i)) → Prop

structure Geo.Formatted (g : Geo) (C : ℝ) : Prop where
  regular (d b) : (g.box d b).Regular
  energy (d b) : (g.box d b).energy ≤ C * formatCost b

structure Magma (Q : Geo → Prop) (P : Payload) : Prop where
  nest {g} : Q g → g.Nesting
  sound {g} : Q g → g.F.Sound
  format : ∃ C > 0, ∀ g, Q g → g.Formatted C
  plate {I : Type} {U : UFrame I} (s : Frame U) (g : I → Geo)
      (strong : U.Strong ℝ) (all : ∀ i, Q (g i)) (bud : s.Budget g) :
    ∃ κ : ∀ i, Skyview (g i), (∀ i, (κ i).Sound) ∧ P s g κ ∧
      ∀ {A : I → Alphabet} (y : ∀ i, (g i).F.board.Flag (A i)),
        s.Grounded g y → s.ClearLaw y κ

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
