module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Bight
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Flight

/-!
# Flight copies between Era lots, after placement on a buoy
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

open Cube

variable {I J : Type} {n : ℕ}

/-- Early enough for focused buoy placement in Era. -/
structure Early {M : Machine I} (s : Station I) (f : Flight M n) : Prop where
  batch : ∀ᶠ i in s.U.f, ∀ t ∈ f.all i, t.addr.batch < s.batch
  before : ∀ᶠ i in s.U.f, ∀ m : Marker, m.word ⊆ (s.K i).tokens → s.batch ≤ m.addr.batch →
    (s.K i).Before (f.all i) m.word

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {x : Lot K I} {y : Lot K J}

namespace Bight

def Couple (B : Bight x y) (X : Cuisine.Box x.M n) (Y : Cuisine.Box y.M n) :=
  (∀ v, Holds x (X.obj v)) →
    ∃ e : ∀ v, B.Spot (X.obj v) (Y.obj v),
      (∀ v, B.spots _ _ (e v)) ∧
      ∀ v w d, Clinks B.L B.R (e v) (e w)
        (mealMap x.U x.v.lamp (X.edge v w d)) (mealMap y.U y.v.lamp (Y.edge v w d))

/-- A matched pair. The right flight need not be early (new deck).
Its full inventory agrees. -/
structure Copies (B : Bight x y) (f : Flight x.M n) (g : Flight y.M n) : Prop where
  same : ∀ᶠ j in y.U.f, g.all j = f.all (B.g j)
  early : Early x.hedge.st f
  couple (t : Buoy I K) : t.Valid x →
    B.Couple (f.box x.v (t.batch x)) (g.box y.v ((t.reindex B.g).batch y))

/-- Both sides can answer flight demands by matched pairs. -/
def Escorts (B : Bight x y) (a : Cuisine.Route x.M) (b : Cuisine.Route y.M) :=
  Abundance x.U a (fun w c _ f => ∃ g, b.Works w c g ∧ B.Copies f g) ∧
  Abundance y.U b (fun w c _ g => ∃ f, a.Works w c f ∧ B.Copies f g)

end Bight

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
