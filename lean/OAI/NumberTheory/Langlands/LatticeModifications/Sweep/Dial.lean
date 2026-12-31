module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Ticket
public import OAI.NumberTheory.Langlands.DG.DMap.DMap

/-!
# Dial gates for sweeps

The idea is to allow gate realizations
after arbitrary further display. Gates can thus be built at the
ultimate prime and just have to pull back quantitatively.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

/-- A priced station along one upper half-plane.
E.g. proper interior-direction slice of a Venue. -/
structure Dial where
  C : DGCat.{0}
  [stable : Stable C]
  price : ℍ → Price C.triCat

attribute [instance] Dial.stable

variable {X Y : Dial}

abbrev Dial.Shows (X Y : Dial) (f : X.C ⟶ Y.C) (s : ℝ) : Prop :=
  ∀ z, f.Shows (X.price z) (Y.price z) s

/-- Enhanced witness to a gate fee. Typically realizes a gate cone
(or transports one by precomposition). -/
structure Gate (X : Dial) where
  E : DGCat.{0}
  [stable : Stable E]
  Q : Price E.triCat
  G : X.C ⟶ E

attribute [instance] Gate.stable

def Gate.fee (g : Gate X) (V : X.C.Obj) : ℝ := g.Q.mass (g.G.obj V)

/-- The price budget at a specified price, and a charge defect
budget (accuracy `η`, which we'd like to make very small). -/
structure Gate.Fits (g : Gate X) (z : ℍ) (η : ℝ) : Prop where
  lower {p V} : (X.price z).Ge p V → g.Q.Ge (p - 1/128) (g.G.obj V)
  upper {p V} : (X.price z).Low p V → g.Q.Low (p + (1+1/128)) (g.G.obj V)
  mass (V) : g.fee V ≤ 3 * (X.price z).mass V
  charge (V) : ‖g.Q.Z (g.G.obj V)‖ ≤ η * (X.price z).mass V


/-- Births marked with a cost, e.g. a seed action applied to
coefficients of some mass. We will apply gates required tiny on
these particular objects. -/
def Stand (X : Dial) : Type := X.C.Obj → ℝ → Prop

def Gate.Tiny (g : Gate X) (R : Stand X) (η : ℝ) : Prop :=
  ∀ {V m}, R V m → g.fee V ≤ η * m

/-- The gate covers the rank missed by β, at all prices on a box.
`r` is a ribbon factor (normalization reciprocal). `k` is a
uniform constant not depending on the aperture. -/
def Gate.Covers (g : Gate X) {A B : X.C.Obj ⥤ X.C.Obj}
    (β : A ⟶ B) (b r k : ℝ) : Prop :=
  ∀ w : ℍ, w.im ≤ 1 → |w.re| ≤ b →
    ∀ V p, r * miss (X.price w) p (β.app V) ≤ k * g.fee V

/-- Latch existence on a bare operation: some gate at testing
price z has controlled defect, covers it for a box of width b,
and is tiny on the specified stand. -/
def Stand.Latches (R : Stand X)
    {A B : X.C.Obj ⥤ X.C.Obj} (β : A ⟶ B)
    (z : ℍ) (b r k η : ℝ) : Prop :=
  ∃ g : Gate X, g.Fits z η ∧ g.Covers β b r k ∧ g.Tiny R η

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
