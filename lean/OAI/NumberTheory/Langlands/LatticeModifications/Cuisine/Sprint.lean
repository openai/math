module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Accord
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Baton

/-!
# Sprints

The terms of a paid wage induction. Eventually used at an era station.
A place is a word slot (typically with annually exact width, and marker
set to qualify). At each suitable slot and fee we have a `spot` on the
total: it already has the desired length, but the actual spread of the
cut through the recipe is only known to be *contained* in that spot.

A sprint at a pitch uses a baton and promises payment for movements on
places: carried cuts **and** gap-free spot. For very large powers of the
pitch we need this only on (d+1)-subcubes. The margin sweep will then
yield that the spot *equals* the actual spread in spite of possible bad
continuity of spreading under all the mask operators.

The baton station is usually only one axis of the wage station. Fee is
a rational; the geometry is elsewhere. Spot intended to be obtained
by limit of approximate coupons.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open Cube PIT Supply Sleeve
open scoped Ac

variable {I : Type} {M : Machine I} {n : ℕ}

/-- Place specification, arguments: word, marker, width, spectator, mass. -/
abbrev Post (M : Machine I) :=
  (I → Tokens) → (I → Marker) → Qty → Battery M → ℝ → Prop

abbrev stackCell (E P : Battery M) : Battery M := fun i => E i ⊗ₒ P i

/-- Word cube at valid places. -/
structure Grid (U : UFrame I) (post : Post M)
    {Y : Fin n → I → Tokens} {P : Battery M} (f : ∀ j, StepOp (Y j) P)
    (A : Vtx n → I → Tokens) (m : I → Marker)
    (x : Vtx n → Qty) (E : Battery M) (c : ℝ) : Prop where
  slot (v) : post (A v) m (x v) (stackCell E P) c
  paves : ∀ᶠ i in U.f, Paves (fun j => Y j i) (fun v => A v i)
  diamond : ∀ᶠ i in U.f, (strideBox f A E).Diamond i

variable [Serre.Available.{0}] {U : UFrame I} {p : Lamps M}
variable {Z : Type} [GeneralizedBooleanAlgebra Z]

/-- Spot as a function of mask, word, marker, width, spectator, mass, fee. -/
structure Spot (r : Recipe U p Z) where
  val (z : Z) (A : I → Tokens) (m : I → Marker) (x : Qty)
      (E : Battery M) (c : ℝ) (b : ℚ) :
    Sb (r.total z x (Batch.word A E)).obj

namespace Wage

/-- Spot covers the share with correct price. -/
structure Offer (w : Wage U p Z) (post : Post M) (q : Spot w.recipe)
    (fee : Qty → ℚ → Z → ℝ) : Prop where
  covers {A m x E c b} : w.pose x b → post A m x E c → ∀ z,
    w.share z x b (Batch.word A E) ≤ q.val z A m x E c b
  price {A m x E c b} : w.pose x b → post A m x E c → ∀ z,
    rk (q.val z A m x E c b) = c * fee x b z

def Matches (w : Wage U p Z) (post : Post M) (q : Spot w.recipe) :=
  ∀ {A m x E c b}, w.pose x b → post A m x E c → ∀ z,
    q.val z A m x E c b = w.share z x b (Batch.word A E)

section

variable (w : Wage U p Z) (q : Spot w.recipe)

/-- Cubical appointment geometry. -/
structure Spins (u : Qty) (g : ℚ) (x : Vtx n → Qty) (b : Vtx n → ℚ) : Prop where
  pose (v) : w.pose (x v) (b v)
  width (v t) : Edge v t → x t = x v + u
  fee (v t) : Edge v t → b t = b v + g

/-- The layer test for a profile on totals. -/
def Settles (B : Box M n) (x : Vtx n → Qty) (z : Z)
    (S : ∀ v, Sb (w.recipe.total z (x v) (B.obj v)).obj) :=
  let X := fun v => (w.recipe.total z (x v) (B.obj v)).obj
  let edge := fun v t e => w.acts z (x v) (x t) (mealMap U p (B.edge v t e))
  ∀ k, demand X edge S (fun _ => ⊥) k ≤ supply X edge S (fun _ => ⊥) k

/-- Edge payments and gap test on the spot. -/
structure SprintsOn {Y : Fin n → I → Tokens} {P : Battery M} (f : ∀ j, StepOp (Y j) P)
    (A : Vtx n → I → Tokens) (m : I → Marker) (x : Vtx n → Qty)
    (E : Battery M) (c : ℝ) (b : Vtx n → ℚ) : Prop where
  edges (v t) (e : Edge v t) : w.Paid (x v) (b v) (x t) (b t)
    ((strideBox f A E).edge v t e)
  settles (z) : w.Settles (strideBox f A E) x z
    (fun v => q.val z (A v) m (x v) (stackCell E P) c (b v))

end

/-- One baton funding the pitch. -/
structure Sprint (w : Wage U p Z) (post : Post M) (q : Spot w.recipe)
    (t : Station I) (u : Qty) (g : ℚ) (d : ℕ) (r : Baton M) : Prop where
  stock : r.Stock t u
  pays {Y : Fin (d+1) → I → Tokens} {P : Battery M} {f : ∀ j, StepOp (Y j) P}
      {A m x E c b} :
    r.Paid t u f → Grid U post f A m x E c → w.Spins u g x b →
      w.SprintsOn q f A m x E c b

/-- Activation terms for an appointment route. Assumed pitches; often
the route is confined to one axis, with only deep-interior pitches requested. -/
def SprintTerms (w : Wage U p Z) (post : Post M) (q : Spot w.recipe)
    (t : Station I) (route : Route M) (d : ℕ) :=
  ∀ u g, route.pitch u g → ∃ r, w.Sprint post q t u g d r ∧
    ∀ φ : Flight M (d+1), φ.Valid t u → r.Paid t u φ.f → route.admits u g φ

/-- The sweep needs no admission for a route. -/
def SprintSupply (w : Wage U p Z) (post : Post M) (q : Spot w.recipe)
    (t : Station I) (pitch : Qty → ℚ → Prop) (d : ℕ) :=
  ∀ u g, pitch u g → ∃ r, w.Sprint post q t u g d r

end Wage

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
