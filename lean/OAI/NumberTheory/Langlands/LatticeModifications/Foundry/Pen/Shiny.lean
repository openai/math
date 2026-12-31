module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Pen.Show
import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Pen.Glint
import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Pen.Gemstone
import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.ViewSlice
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart.MapFlat
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.ChartBasic

/-!
# Displayed shine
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
variable (h : r.Sound)
include h

theorem positive (D : Badges) :
    ∃ X, ∃ f : Mor X _, (g.glass.pages r.tray D).mem f ∧ ∀ v,
      ((A.eye v).eval.map (((P.player d).card r).base D).up).range =
        ((A.eye v).eval.map ((P.H.seq d.via).map f)).range := by
  obtain ⟨X,f,i,j⟩ := P.base_paint h D
  exact ⟨X, f, i, fun v => range_arrow (d.eye v) j⟩

variable [FurnaceKit] [ChartKit]

theorem valid : ((P.player d).card r).Valid r.tray.badges :=
  (ChartKit.law _ _).map _ (P.bright h).valid

omit [FurnaceKit] [ChartKit] in
theorem signed_plain (D : Badges) :
    (((P.player d).card r).signed ⟨D, ∅⟩).proj = (((P.player d).card r).col ⟨D, ∅⟩).proj :=
  (d.via.map_seq _ _).symm.trans <| (congrArg d.via.map ((P.polish h).empty D)).trans
    ((P.piece r).proj_col_map d.via _)

theorem negative (c : Cell Badge) (hc : c.Fits r.tray.badges) :
    ∃ X, ∃ f : Mor _ X, (g.glass.columns r.tray c).mem f ∧ ∀ v,
      let p := (((P.player d).card r).col c).proj
      ((A.eye v).eval.map (p ≫ₐ (((P.player d).card r).signed c).down)).ker =
        ((A.eye v).eval.map (p ≫ₐ (P.H.seq d.via).map f)).ker := by
  by_cases e : c.G = ∅
  · have same : (((P.player d).card r).signed c).proj =
          (((P.player d).card r).col c).proj := by
      obtain ⟨D, G⟩ := c
      change G = ∅ at e
      subst G
      exact P.signed_plain d h D
    refine ⟨_, aid _, Palette.Out.full, fun v => ?_⟩
    dsimp only
    erw [AF.map_aid, Mor.seq_aid]
    exact kernel_unit (A.eye v).eval ((P.valid d h).quotient.col (c := c) hc.sub) same
  · obtain ⟨X, f, i, j⟩ := ((P.polish h).onyx hc e).paint
    exact ⟨X, f, i, fun v => ker_arrow (A.eye v).eval (ArrowEq.rfl.seq (j.map d.via.toAF))⟩

end Pen

end Foundry

end OAI.NumberTheory.Langlands.LatticeModifications
