module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shades.Family
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Squeeze
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Charge

/-!
# The vertical exhaustion criterion

On every ordinary mark of the requested positive widths.
After scalar reduction to the window *and*, optionally, passage
to an even shorter slit therein. Relative to a choice of reduction (shade).

To measure this without more choices (lifts through specialization
etc.), reduce the coupons to the narrow lamp, then apply the slit
scalar contraction. Compare these in the actual reduced objects
against the narrow plate cuts: both directions' rank gaps in marker
units should tend to zero as the sequence of vertical fees goes out
through the gallery depths. More precisely: for each ordinary mark,
for all sufficiently large depths in the gallery,
both normalized gaps ≤ ε, on almost all years.

This is meant on ordinary marks themselves, not only on recovered
records, after the runoff cutoff etc. It's a test of the ordinary
*sections meeting* a posited condition; the comparison is on
*subobjects* and not just their prices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open PIT Filter
open scoped Ac

variable {I : Type} {M : Machine I} {p q : Lamps M}

/-- Scalar slit after reduction. We typically use the central scalar
corresponding to τ of the amount taken off, so that at zero this
uses the full scalar window. -/
def slitMap (u : Shades p q) (t : Scalars q) (i) (X : (M.bench i).N) :
    Mor ((p i).eval X) ((u i).incl ((q i).eval X)) :=
  (u i).reduce X ≫ₐ (u i).incl.map ((t i).app _)

/-- Compare two subobjects to a given tolerance in both directions,
in the normalized lamp gap per unit. -/
def Close {B : Bench} (r : Lamp B) {X : r.C} (a b : Sb X) (unit ε : ℝ) : Prop :=
  r.gap a b / unit ≤ ε ∧ r.gap b a / unit ≤ ε

/-- Vertical exhaustion criterion, on every ordinary mark. -/
def Limit (s : PIT.Station I) (u : Shades p q) (t : Scalars q)
    (v : ℕ+ → Plate p) (x : Qty) (k : Plate q) : Prop :=
  ∀ A m, OrdMark s x A m →
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ᶠ i in s.U.f,
      Close (p i)
        ((slitMap u t i _).push ((v n).cut i (A i)))
        ((u i).incl.sub (k.cut i (A i)))
        (s.unit m i) ε

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
