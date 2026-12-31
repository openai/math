module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Display
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Outcome
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Pen.Charm
import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.ViewSlice

/-!
# The displayed outcome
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

abbrev sight : Spot W A (P.H.seq d.via) :=
  fun v _ p => d.cut v (P.e p)

def player : Outcome g W A (P.H.seq d.via) where
  card r := (P.piece r).map d.via
  pin w p := d.via.map (aid _ - (P.charm w p).proj)

theorem pins (w : Sigils) (p : W.pred ((B.lib S).v w)) (h : w = ∅ → p = ⊥ ∨ p = ⊤) :
    (P.player d).Pins (P.sight d) w p := by
  let q := P.charm w p
  have c := P.charms _ _ h
  obtain ⟨X, f, hf, up⟩ := c.paint
  refine ⟨?_, ?_, X, f, hf, fun v => ?_⟩
  · change d.via.map _ ≫ₐ d.via.map _ = d.via.map _
    erw [← d.via.map_seq, compl_idempotent c.split]
  · intro v
    have r : q.down ≫ₐ q.up ≫ₐ q.down = q.down := by rw [c.split, Mor.seq_aid]
    exact (view_compl (d.eye v) c.split).1.trans
      ((d.kernel v r).trans (congrArg (d.cut v) c.ker))
  · exact (view_compl (d.eye v) c.split).2.trans (range_arrow (d.eye v) up)

end Pen

end Foundry

end OAI.NumberTheory.Langlands.LatticeModifications
