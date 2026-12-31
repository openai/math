module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Empire
public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Rig
import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Column
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Concert
import OAI.NumberTheory.Langlands.LatticeModifications.AlmanacClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.CoastClosure

/-!
# Oasis day

Activation closure for arithmetic actual Era.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter Oasis

theorem empire [DayKit] :
    ∀ᶠ t : Day in Day.daytime, ∀ p, t.S.Strong p →
      ∀ e (l : t.S.Scope p) (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p)),
      ∀ {a : t.S.QuakeShape} (g : Dial l a),
        Empire t.d (Crest.rig h) g := by
  let := PIT.openWater
  let := PIT.harborCore
  let := Cuisine.Tide.coast
  filter_upwards [Day.orchestra] with t concert
  intro p strong e l h a g
  obtain ⟨gate,music⟩ := concert _ strong _ _ h g
  exact gate.empire (t.almanac _ strong e l).1 (music.upgrade gate)

end OAI.NumberTheory.Langlands.LatticeModifications.Day
