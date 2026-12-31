module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Desk

/-!
# Admissible desks and approximation bounds

At station level the only numerical control needed by the measurement
consumer is a persistent bound on approximation costs up to tolerance ε.
The fusion, optimality and compactness consumers will be expressed entirely
in this language. Stationary arithmetic realizations come into play
at input and output. This avoids ordered approximation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity


/-- Station world, data. One campus will work throughout inverse transport
at fixed precision. -/
structure Campus (t : Terrain) where
  /-- Predicate on desk with approximation bounds. -/
  Admits : (D : Desk t) → (ℝ → ℝ → D.F.Single → Prop) → Prop

namespace Campus

variable {t : Terrain}

/-- A desk with approximation bounds, admitted into the world. -/
structure Kiosk (W : Campus t) extends Desk t where
  /-- Has approximants at error tolerance ε and cost budget c. -/
  Apx : ℝ → ℝ → F.Single → Prop
  admits : W.Admits toDesk Apx

variable {W : Campus t}

instance : CoeOut W.Kiosk (Desk t) := ⟨Kiosk.toDesk⟩

/-- A push does not worsen approximation bounds. -/
def Saves (D E : W.Kiosk) (u : D.Push E) : Prop :=
  ∀ {ε c x}, D.Apx ε c x → E.Apx ε c (u.f x)

/-- Basic campus regularity and approximation calculus. -/
structure Regular (W : Campus t) : Prop where
  rich (D : W.Kiosk) : D.Rich
  relax (D : W.Kiosk) {ε c ε' c' x y} (h : D.Apx ε c x)
      (hd : ε + dist x y ≤ ε') (hc : c ≤ c') : D.Apx ε' c' y
  apx_bot (D : W.Kiosk) : D.Apx 0 0 ⊥
  apx_inf (D : W.Kiosk) {ε c ε' c' x y} (h : D.Apx ε c x) (h' : D.Apx ε' c' y) :
    D.Apx (ε + ε') (c + c') (x ⊓ y)
  apx_sup (D : W.Kiosk) {ε c ε' c' x y} (h : D.Apx ε c x) (h' : D.Apx ε' c' y) :
    D.Apx (ε + ε') (c + c') (x ⊔ y)
  cheap (D : W.Kiosk) (x : D.F.Single) {ε} (hε : 0 < ε) : ∃ c, D.Apx ε c x
  horiz : ∃ c, ∀ (D : W.Kiosk) (x : D.H.Single), D.Apx 0 c (D.hf x)

end Campus

end OAI.NumberTheory.Langlands.GaloisReciprocity
