module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ActualHasse
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Film.Kindling

/-!
# Hasse criterion with actual labels — stage version
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Film

open AG Space GD Filter

variable {R : Roster} {D : Setting R} {S : Shape R} (X : Film D S)

/-- Passing the section test on (a union of) actual loci. -/
def PassesDay (c : Clasp S) (e : (X.O.level : ℕ∞) ≤ c.l) (B : Set R.I)
    (L : EPicR X.Y.gd) (d : D.D) : Prop :=
  ∀ y, ptMap (X.wall c e) y ∈ c.actualStratum X.screen e B d →
    ∃ ds : Set D.D, d ∈ ds ∧
      (X.hearth c e).gd.Flammable
        (ptMap (X.wall c e) ⁻¹' ⋃ d' ∈ ds, c.actualLocus X.screen e d')
        (EPicR.pull (X.leaveMap c e) L) y

/-- Passing, with precision thresholds allowed to depend on the actual label. -/
def ActualBurn (L : EPicR X.Y.gd) (B : Set R.I) : Prop :=
  ∃ᶠ a in atTop, ∀ d, ∀ᶠ q in Eon.high,
    ∀ (h : q.Valid (S.arrow B) a) (e : (X.O.level : ℕ∞) ≤ q.l),
      X.Tempered h.brooch e B → X.PassesDay h.brooch e B L d

variable {X} {L : EPicR X.Y.gd} {B : Set R.I}


theorem ActualBurn.burn_conditional
    (law : ActualLaw S) (few : FewDays S)
    (wind : ∀ U : Subgroup R.JAll, IsOpen (U : Set R.JAll) → Gust D U)
    (v : X.screen.Valid) (t : X.Temperate)
    (pass : X.ActualBurn L B) : X.Burn L B := by
  refine t.burn (pass.mono fun a n => ?_)
  have g := few.delegates (B := B) (a := a) v
    (fun _ h e d => X.Tempered h.brooch e B → X.PassesDay h.brooch e B L d) n
  apply Eventually.frequently
  filter_upwards [g] with q z h e u δ y m
  have w := law.everyDay v h e (wind _ (law.op h))
  exact (z h e w).flammable w B u.charted u.fresh (ptMap (X.wall _ e))
    (isOpen_home u.taut) (stable_home u.taut) _ δ y m
    (fun _ pd => pd u y)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Film
