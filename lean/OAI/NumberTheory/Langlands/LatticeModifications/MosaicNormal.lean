module

public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicDefs
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Universal polynomial for a mosaic

The variables x on steps stand for Chern classes of the step lines,
with **unsigned** convention: bigger lattice modulo smaller. Thus x is
minus the determinant jump in an initial downward reading (and plus
for upward).

For each polygon and each of its edges, express the class U of the
corresponding grade by
* zero on an idle step,
* the step line on a step going down in polygon orientation,
* n minus the step line on a step going up in polygon orientation.

Thus U is represented as the sum of the step line (tag true)
and a trivial line (tag false) with multiplicities. The normal class
will be the sum over polygons and pairs of edges i < j in polygon
orientation, of Ui dual tensor Uj.
Here we form the corresponding universal Chern series c₀,… (a
power series since the expression uses negative multiplicities).
Only terms up to m=dim are needed. Then we form the characteristic
polynomial N(d)=∏(root−d).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PowerSeries

variable {n : ℕ} {E : Type} {w : List (Step n E)}

open Classical in
/-- Multiplicities in the virtual grade. -/
def Polygon.mult (b : Polygon w) (i : b.Edge) (r : Bool) : ℤ :=
  if (b.step i).factor = b.factor then
    if (b.step i).down then if r then 1 else 0
    else if r then -1 else n
  else 0

namespace Mosaic

variable (a : Mosaic w) {A : Type*} [CommRing A]

/-- First Chern class of a term. -/
def root (x : Fin w.length → A) (b : Polygon w) (i : b.Edge) (r : Bool) : A :=
  if r then x (b.edge i) else 0

lemma lineUnit (z : A) : IsUnit (1 + C z * X) :=
  isUnit_iff_constantCoeff.mpr (by simp)

def cLine (z : A) : A⟦X⟧ˣ := (lineUnit z).unit

lemma coe_cLine (z : A) : (cLine z : A⟦X⟧) = 1 + C z * X := rfl

def seriesBlock (x : Fin w.length → A) (b : Polygon w) : A⟦X⟧ˣ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, ∏ r, ∏ s,
    (cLine (root x b j s - root x b i r)) ^ (b.mult i r * b.mult j s)

/-- Total Chern series. -/
def series (x : Fin w.length → A) : A⟦X⟧ˣ :=
  ∏ b : a.Block, seriesBlock x b.val

/-- Universal Chern class. -/
def c (x : Fin w.length → A) (j : ℕ) : A :=
  coeff j (a.series x).val

/-- Universal normal polynomial. -/
def normal (x : Fin w.length → A) (d : A) : A :=
  ∑ j ∈ Finset.range (a.dim + 1), a.c x j * (-d)^(a.dim - j)

/-- (N(0)−N(d))/d. -/
def defect (x : Fin w.length → A) (d : A) : A :=
  ∑ j ∈ Finset.range a.dim, a.c x j * (-d)^(a.dim - j - 1)

end Mosaic
end OAI.NumberTheory.Langlands.LatticeModifications
