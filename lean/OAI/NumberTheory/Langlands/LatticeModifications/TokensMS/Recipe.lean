module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Dawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.Fire
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Excess
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Gear

/-!
# Signed section recipe

For the `def:separated` dictionary.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Supply Dust PIT Filter
open scoped Ac

namespace TokensMS

/-- A mill uses fresh pairs (hot multipliers or their projections). -/
def Fresh {N : Ac.{0}} [Tensor N] (m : Mill N Badge) (B : Badges) (r : N → ℝ) : Prop :=
  ∀ H, H ⊆ B.powerset → ∀ j ∈ H, Fire.Open r ⟨_, m.r.turn H j⟩

variable {K : Ac.{0}} [Tensor K] {S : Script}

/-- One stage. Given tray, raw section data including their ordinary
basis (quotient description separately), validity at
the lamp, actual graded algebra agrees, fresh multipliers. -/
structure PartialRecipe (x : Emission.Year K S) (m : S.Record) (w : Weave x.bench.N Badge) : Prop where
  valid : w.Valid m.tray.badges
  light : w.toMill.Light x.bench.rank m.tray.badges
  fresh : Fresh w.toMill m.tray.badges x.bench.rank
  agrees : Book.Agrees m.tray.kit.tokens (x.gear m).book (m.tray.weaveBook w)
  support : (x.gear m).On m.tray.kit.tokens

/-- Rank specialization has no specialization gap: the solutions evaluated
through the lamp have full literal nullity. -/
structure Recipe (x : Emission.Year K S) (m : S.Record) (w : Weave x.bench.N Badge) : Prop
    extends PartialRecipe x m w where
  solution (c : Cell Badge) : c.Fits m.tray.badges → ∀ {X : x.lamp.C}
      (f : Mor X (x.lamp.eval (w.cell c).col)), f ≫ₐ x.lamp.eval.map (w.cell c).d = 0 →
      f ≫ₐ x.lamp.eval.map (w.retract c ≫ₐ w.inc c) = f

end TokensMS

end OAI.NumberTheory.Langlands.LatticeModifications
