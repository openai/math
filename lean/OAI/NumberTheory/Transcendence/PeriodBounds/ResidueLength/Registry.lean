module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.DoublingClosure
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.Contractions
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FiniteTests

/-!
# Recentering on the registry of arenas

*Arithmetic estimates* H2 and H4c. A particular choice is `F.ink`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

namespace ThermalInput

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Filter
open scoped Alphabet NNReal

variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
  (r : F.Registry)
attribute [local instance] Registry.fold

open HodgeBounds.InputTests Topology

/-- Synchrony with room tests at a generating filter. -/
def CompatibleCasts {A : Arena} (p : F.ShiftRealization A)
    (s : p.G.Season F (Dome F.C F.Bin)) : Prop :=
  ∃ l : Filter (p.G.Cast F (Dome F.C F.Bin)),
    DoubleCast.roll DoubleCast.dbl l = s.L ∧
    (∀ᶠ i in l, i.cueN = i.n) ∧
    l.map (fun i => (i.n, i.cueJ)) = shows F ∧
    ∀ {X : Type} [Alphabet X] (x : p.G X) {a},
      Expose F a (p.showIn X x) →
      Tendsto (fun i => dist (a i.n i.cueJ) (i.act x) / F.unit i.n) l (𝓝 0)

/-- Additional coherence properties of the chosen imprint. -/
structure ShiftCompatibility (p : F.SynchronizedShift r.A) : Prop where
  across {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y]
    (o : F.old X ⇝ F.old Y) (y : F.fresh X ⇝ F.fresh Y)
    (key :
      F.oldTileKey X X Equiv.addLeft ⨟ o ⨷ y = o ⨷ y ⨟ F.oldTileKey Y Y Equiv.addLeft)
    (beam : ∀ t, run o (F.beam X t) = F.beam Y t)
    (tile : ∀ t : ℝ≥0, run y (F.tile X 0 t) = F.tile Y 0 t)
    (a : r.A X) (b : r.A Y) (h : run o (r.embed a) = r.embed b)
    (T : ℝ≥0) :
    run y (p.showIn X (p.w.send T a)) = p.showIn Y (p.w.send T b)
  higher {X Y : Type} [Alphabet X] [Alphabet Y]
    (g : F.fresh X ⇝ F.fresh Y) (w : ∀ n, F.page n X ⇝ F.page n Y)
    (ok : ∀ᶠ n in atTop, ∀ᶠ j in F.u, w n = F.hatch (g.g n) j)
    (x : p.G X) (y : p.G Y) (h : run g (p.showIn X x) = p.showIn Y y)
    (a : ∀ c : p.G.Cast F (Dome F.C F.Bin), Dome F.C F.Bin (F.page c.n X))
    (ha : p.season.Plays x a) :
    p.season.Plays y (fun c => run (w c.n) (a c))
  split {X : Type} [Alphabet X] [AddCommGroup X]
    (s T : ℝ≥0) (h : T ≤ s) (x : r.A X) (hx : Arena.Caps 0 T x) :
    (Backdraft.cold F X).flow s
        (run (Backdraft.key F X) (r.embed x ⊠ F.tile X 0 T)) =
      p.showIn X (p.w.send T x) ⊠ F.beam X (T - (s : ℝ))
  ride : F.CompatibleCasts p.toShiftRealization p.season

end ThermalInput

class GlobalRecentering : Prop extends OriginalSpaceLaws where
  imprint [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] (r : F.Registry) :
    letI := r.fold
    ∃ p : F.SynchronizedShift r.A, F.ShiftCompatibility r p

namespace ThermalInput

variable [GlobalRecentering] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]

def ink : F.SynchronizedShift F.A := (GlobalRecentering.imprint F F.R).choose

theorem gloss : F.ShiftCompatibility F.R F.ink := (GlobalRecentering.imprint F F.R).choose_spec

theorem sustainedInk : DoubleCast.StableDoubling F.ink.season := by
  intro P
  obtain ⟨_, e, _⟩ := F.gloss.ride
  rw [← e]
  exact DoubleCast.persist

abbrev G : Glow F.A := F.ink.G

end ThermalInput
end OAI.NumberTheory.Transcendence.PeriodBounds
