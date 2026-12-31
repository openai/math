module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WideFeeDial
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun

/-!
# Telescoping a pair of paid apertures: ordinary width criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open Filter
open scoped Ac

variable {I D ι : Type} {M : Machine I}

/-- Two-way estimate on ordinary columns. -/
def BiOrd {p : Lamps M} (s : Station I) (x : Qty) (P Q : Plate p) : Prop :=
  OrdLE s x P Q ∧ OrdLE s x Q P

namespace Office

/-- Two periods (depth = narrow width and depth = excess width).
Realized by actual actor arrows already on the unit. -/
structure Cleat (o : Office M D) where
  scalar : Scalars o.lamp
  sun : Sun M
  acts i X : sun.acts o.toViewer i X = (scalar i).app _

/-- A change of aperture. Read narrow prices in wide units
(via `shadow`; a purely annual transport), then compare **exactly**
after taking readings at Live prices (via `BiOrd`).

* The high shelves coincide.
* The narrow low shelf read in the wide room is the push of high along the
first period.
* The same shelf is the pull of wide low along a second period.

These three comparisons are what allow **four-term** periodicity in the
quotient room at a live reading. -/
def Telescopes (a b : Office M D) (s : Station I) (h : Heading D ι) (r : ℝ) : Prop :=
  a.mask = b.mask ∧ 0 ≤ r ∧
  ∃ (f g : b.Cleat) (shadow : D → Bool → Plate b.lamp) (K : ℝ),
  (∀ᶠ i in s.U.f, ∃ t : Lamp.Prefix (a.lamp i) (b.lamp i) r K, ∀ d k A,
    t.dial.copy t.eq ((a.duo.cut d k).cut i A) = (shadow d k).cut i A) ∧
  Compat s f.scalar ∧ Compat s g.scalar ∧
  ∀ x d, h.live x d →
    BiOrd s x (shadow d false) (b.duo.hi d) ∧
    BiOrd s x (shadow d true) ((b.duo.hi d).push f.scalar) ∧
    BiOrd s x (shadow d true) ((b.duo.lo d).pull g.scalar)

end Office

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
