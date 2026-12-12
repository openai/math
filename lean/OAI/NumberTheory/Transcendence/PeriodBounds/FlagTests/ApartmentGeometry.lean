module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Pairing
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Energy
public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Basic

/-!
# Apartment geometry

*Arithmetic estimates* B9 and parts of B6, B8. `ApartmentIsometries` is the full geometry
on apartments (including centered membership). In cold outer
coordinates this holds; for arbitrary paired prices we have component
membership and contraction, and full geometry if additionally in the
FlagTemplateLaws (admissible prices).

Backs the conditional template assertions: given a FlagTemplateLaws and the
comparison setup, the intended products in adapted bases give points
in the Euclidean apartments with the distance formula. Even for
prices not in the FlagTemplateLaws, such products are well defined given
the filtrations and in the lattice component.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice Circuit
open Screen

variable [OperatorBounds] {ι : Type} {m : ValuedScale ι}

structure ApartmentIsometries (s : Screen m) : Prop where
  point {n : ℕ} {X Y : Safe m} (hX : X.Warm) {d : Deck X Y n} {p}
    (x : d.Pick p) :
    s.Sharp x.track ∧ Balanced (hallO ..) (s.cell x.track)
  metric {n : ℕ} {X Y : Safe m} (hX : X.Warm) {d : Deck X Y n} {p q}
    (x : d.Pick p) (y : d.Pick q) :
    dist (s.view x.track) (s.view y.track) ^ 2 = energy X.rate (p.lim-q.lim)
  interpolate {n : ℕ} {X Y : Safe m} (hX : X.Warm) {d : Deck X Y n} {p q r}
    (x : d.Pick p) (y : d.Pick q) (z : d.Pick r) (t : unitInterval)
    (e : r.lim = (1 - (t:ℝ)) • p.lim + (t:ℝ) • q.lim) :
    CAT.chord (s.cell x.track) (s.cell y.track) t = s.cell z.track

structure Passage (C : PriceSystem ι) (b : ColdModel C.mood) : Prop where
  frame {n : ℕ} {X Y : Safe C.mood} (hX : X.Warm) {d : Deck X Y n} {p}
    (x : d.Pick p) :
    (live C).InFrame x.track
  cheap {n : ℕ} {X Y : Safe C.mood} (hX : X.Warm) {d : Deck X Y n} {p q}
    (x : d.Pick p) (y : d.Pick q) :
    dist ((live C).view x.track) ((live C).view y.track) ^ 2 ≤
      energy X.rate (p.lim-q.lim)

  exact (g : FlagTemplateLaws C) : ApartmentIsometries (live C)
  calls (g : FlagTemplateLaws C) {n : ℕ} {X Y : Safe C.mood} (hX : X.Warm)
    {d : Deck X Y n} {p q} (x : d.Pick p) (y : d.Pick q) :
    call ((live C).view x.track) ((live C).view y.track) =
      call (b.screen.view x.track) (b.screen.view y.track)

structure FlagApartmentLaws : Prop where
  kiln : OperatorBounds
  cold [OperatorBounds] {ι : Type} {m : ValuedScale ι} {b : ColdModel m} {v}
    (h : b.RealizesProfile v) : ApartmentIsometries b.screen
  paired [OperatorBounds] {ι : Type} {C : PriceSystem ι} {b v} (h : Pairing C b v) :
    Passage C b
  gaussian [OperatorBounds] {ι : Type} {C : PriceSystem ι} (g : FlagTemplateLaws C)
    {X : Safe C.mood} (hX : X.Warm) (a b : ℝ) :
    CentroidCosts.relative (C.ghz X a a) (C.ghz X b b) =
      ProbabilityTheory.gaussianReal 0 (X.rate * (a-b)^2).toNNReal

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
