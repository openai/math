module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Desk.Fusion
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Desk.Inset
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Campus.Terminal
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Desk.Saturation

/-!
# Campus axioms/preferences for measurements through terminal upgrade
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Campus


variable {t : Terrain}

/-- Closure properties of the fixed world.
In the deterministic-agreement and Pose stage we will also have a realization
in arithmetic slots and an additional test for self-fusions. -/
structure World (W : Campus t) : Prop extends W.Regular where
  /-- Fuse two desks. -/
  fusion (D E : W.Kiosk) :
    ∃ (J : W.Kiosk) (l : D.Push J) (r : E.Push J),
      Desk.Fusion l r ∧ Saves D J l ∧ Saves E J r
  /-- Push to a saturated desk. -/
  saturation (D : W.Kiosk) :
    ∃ (E : W.Kiosk) (u : D.Push E), E.Saturated ∧ Saves D E u
  /-- Restrict to any horizontal cut as new station. -/
  inset (D : W.Kiosk) (x : D.H.Single) (hx : 0 < rk x) :
    ∃ (E : W.Kiosk) (r : E.Inset D), r.top = x
  /-- Terminal limits, upgrading uniform approximations across a sequence. -/
  terminal : W.Terminal

end OAI.NumberTheory.Langlands.GaloisReciprocity.Campus
