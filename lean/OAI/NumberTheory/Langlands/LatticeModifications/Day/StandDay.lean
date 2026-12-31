module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Rig
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Stand

import OAI.NumberTheory.Langlands.LatticeModifications.Day.EmpireDay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.DailyLaw.CloseDaily
import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.AtStand

/-!
# UV news at an actual Era pose
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open ArithmeticShtukas

open _root_.Filter Oasis

theorem uvStand [DayKit] :
    ∀ᶠ t : Day in Day.daytime, ∀ p, t.S.Strong p →
      ∀ e (l : t.S.Scope p) (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p)),
      ∀ {a : t.S.QuakeShape} (g : Dial l a),
      let R := Crest.rig h
      ∀ {I : Type} {U : UFrame I} [U.CI] {x : Slab (t.W.act p e).outpost l a U} {w} (ρ : ℝ),
        x.Licensed t.d R.ask g → Tendsto w U.f atTop → 0 < ρ →
        TagSynch ρ (Anchor.Cradle.residual t.S p) (x.t.venue.tag g.pair.x) →
        UV.Stand t.d R.ask g ρ (R.career x g w) (R.movies x g w) x.T x.t := by
  have := Bear.DailyLaw.proved
  filter_upwards [empire] with t law
  intro p hs e l h _ g _ _ _ _ _ _ ρ lic lim pos sync
  exact (law p hs e l h g).stand lic lim pos sync.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Day
