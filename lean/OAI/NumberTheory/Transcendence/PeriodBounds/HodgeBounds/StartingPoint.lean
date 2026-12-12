module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LayoutData
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Pin

/-!
# Start startsAt condition

Puiseux series pin down the prescribed grip.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.WindingLayout

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {b : TestBlocks V}
    {j : b.B} (L : WindingLayout b a) {e : ℕ+}

def Pinned (s : L.InitialConstraint e j none) : Prop :=
  s.Upper ∧ ∃ x, s.Pins qbar.val.toRingHom (L.grip j).z x ∧
    x.comp (L.drop j).ψ = (L.grip j).frame

def LoopData.Pinned {t : Tent V} {L : WindingLayout b a} (m : L.LoopData t e) : Prop :=
  ∀ j, L.Pinned (m.rig.start j)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.WindingLayout
