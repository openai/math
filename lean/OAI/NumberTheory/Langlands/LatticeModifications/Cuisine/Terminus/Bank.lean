module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Currency

/-!
# Station wage account

Above a live bare recipe, a wage is circulating if the credit works
with tape moves between fees equal (and with neutral currents).
This is separate from payment amounts and renewal.

For a circulating wage:
* paid at absolute rates iff awarded at corresponding normalized rates;
* normalized award transfers either way across a bridge with bare and
  credit comparison.

`Circulates` is proved locally in both stations of a transfer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}

open Stereo

structure Circulates (x : Lot K I) (t : Twin) (wide : Qty → Prop)
    (w : Wage x.U x.v.lamp Z) : Prop where
  wide {q b} : w.pose q b → wide q
  steady {q b} : w.pose q b → Steady x t q (w.cut q b)
  carries {q b q' a y d c a' y' d' c'} :
    w.pose q b → Ship x q a y d c → w.pose q' b → Ship x q' a' y' d' c' →
    q ≤ q' → (∀ᶠ i in x.U.f, y i ≤ y' i) → ∀ f : Tape x.M a a',
      (mealMap x.U x.v.lamp f).push (w.cut q b a) ≤ w.cut q' b a'

structure Tied (B : Bight x y) (w : Wage x.U x.v.lamp Z) (w' : Wage y.U y.v.lamp Z) : Prop where
  pose (q b) : w.pose q b ↔ w'.pose q b
  compares {q b} : w.pose q b → Compares B q (w.cut q b) (w'.cut q b)

variable [GeneralizedBooleanAlgebra Z]


structure Bank (x : Lot K I) (t : Twin) (r : Recipe x.U x.v.lamp Z)
    (wide : Qty → Prop) extends Dock x t r wide where
  ci : x.U.CI
  av : Availability x.U x.v.lamp
  live : Live x.hedge.st r wide

variable {t : Twin} {wide : Qty → Prop}
variable {w : Wage x.U x.v.lamp Z} {w' : Wage y.U y.v.lamp Z}
variable (X : Bank x t w.recipe wide) (Y : Bank y t w'.recipe wide)
variable (c : Circulates x t wide w) (c' : Circulates y t wide w')
variable {ρ r : Wage.Rates Z}

include c

theorem awarded_iff_pays
    (cur : ∀ q b, w.pose q b → Currencies X.toGeo ρ r q b) :
    Awarded x w ρ ↔ w.Pays x.hedge.st r := by
  let := X.ci
  constructor
  · intro aw
    obtain ⟨_,g,_⟩ := X.live
    refine ⟨fun p s => (aw _ _ p).amount X.av (cur _ _ p) s (g.earns (c.wide p) s),?_⟩
    intro b q a y d l q' a' y' d' l' p s p' s' e e' f
    exact ⟨g.sends (c.wide p) s (c.wide p') s' e e' f, c.carries p s p' s' e e' f⟩
  · intro h q b p
    exact award_of_amount X.av (cur _ _ p) (fun s => h.amount p s)

theorem awarded_normalized :
    Awarded x w (normalized X.toGeo r) ↔ w.Pays x.hedge.st r :=
  awarded_iff_pays X c (fun _ _ p => currencies_normalized (X.white (c.wide p)))


theorem awarded_absolute :
    Awarded x w ρ ↔ w.Pays x.hedge.st (absolute X.toGeo ρ) :=
  awarded_iff_pays X c (fun _ _ _ => currencies_absolute)

variable {B : Bight x y} (G : Bridge B) (pass : B.Pass wide w.recipe w'.recipe)
include X Y c' G pass

theorem awarded_iff (h : Tied B w w') :
    Awarded x w ρ ↔ Awarded y w' ρ := by
  have k (q b) (p : w.pose q b) :=
    award_iff X.toDock Y.toDock G pass (b := b) ρ (c.wide p)
      (c.steady p) (c'.steady ((h.pose ..).mp p)) (h.compares p)
  constructor
  · intro a q b p'
    have p := (h.pose ..).mpr p'
    exact (k q b p).mp (a q b p)
  · exact fun a q b p => (k q b p).mpr (a q b ((h.pose ..).mp p))

theorem pays_absolute_iff (h : Tied B w w') :
    w.Pays x.hedge.st (absolute X.toGeo ρ) ↔
      w'.Pays y.hedge.st (absolute Y.toGeo ρ) := by
  rw [← awarded_absolute X c, ← awarded_absolute Y c']
  exact awarded_iff X Y c c' G pass h

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
