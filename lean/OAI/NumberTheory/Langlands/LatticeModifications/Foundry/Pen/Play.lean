module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Pen.Show
import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Pen.Shiny
import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Pen.Mark
import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Pen.CharmSame
import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Pen.Gemstone
import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Cob
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart.MapFlat
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.ChartBasic

/-!
# The displayed pen wins
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Supply Dust

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {W : WireSys B.N}

open Fabric

namespace Foundry

namespace Pen

variable (P : g.Pen W) {r r' : (B.script S W).Record}

variable {A : Armor} (d : Display P.T A)

theorem reads (h : r.Sound) (v) (D : Badges) :
    ((A.eye v).eval.map (((P.player d).card r).π D)).ker =
      P.sight d v _ (g.raw W r D) := by
  let q := (P.piece r).base D
  have r : q.down ≫ₐ q.up ≫ₐ q.down = q.down := by
    rw [show q.Split from (P.base_charms h D).split, Mor.seq_aid]
  exact (d.kernel v r).trans (congrArg (d.cut v) (P.core_eq h D))

variable [FurnaceKit] [ChartKit]

theorem marks (h : r.Sound) (v) (c : Cell Badge) (f : c.Fits r.tray.badges) :
    ((A.eye v).eval.map (((P.player d).card r).cob c)).ker =
      P.sight d v _ (g.ink W r c) := by
  have k := P.bright h
  refine (view_cob ((P.piece r).map d.via) c (A.eye v).eval
    ((P.valid d h).quotient.col (c := c) f.sub)).trans ?_
  rw [← map_obs]
  have r₀ : let z := obs ((P.piece r).col c) ((P.piece r).signed c); z ≫ₐ z ≫ₐ z = z := by
    dsimp only
    rw [k.obs_idem f, k.obs_idem f]
  exact (d.kernel v r₀).trans (congrArg (d.cut v) ((k.obs_null f).trans (P.ker_test h c)))

theorem good (meter : ∀ v : A.View, (A.eye v).toll.Meter) :
    (P.player d).Good (P.sight d) where
  pins := P.pins d
  card {r} h := {
    valid := P.valid d h
    flat := (P.piece r).flat_through d.via (P.polish h).flat
    firm := fun v => (ChartKit.law (P.piece r) _).map_firm d.via
      (p := weight P.T) (d.rank v) (d.cost v) (meter v) (P.bright h).firm
    positive := P.positive d h
    negative := P.negative d h
    ker := P.reads d h
    mark := P.marks d h
  }
  agree h e := (ChartKit.law _ _).agrees_map d.via (P.piece_same h.names e)

/-- Export over an equality of tensor functors and observations. -/
theorem wins (meter : ∀ v : A.View, (A.eye v).toll.Meter)
    {L : TFun B.N.op A.B.N} (eq : P.H.seq d.via = L) (see : Spot W A L)
    (vis : ∀ v X p, HEq (P.sight d v X p) (see v X p)) :
    ∃ s : Outcome g W A L, s.Good see := by
  subst L
  have e : P.sight d = see := funext fun v => funext fun X => funext fun p =>
    eq_of_heq (vis v X p)
  subst see
  exact ⟨_, P.good d meter⟩

end Pen

end Foundry

end OAI.NumberTheory.Langlands.LatticeModifications
