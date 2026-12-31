module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Pen.Charm
public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Polish
import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Pen.Glint
import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Dyed
import OAI.NumberTheory.Langlands.LatticeModifications.Book.TensorBookValid

/-!
# The piece is polished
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

include P in
theorem sep (t : Tray) : (g.mill t).b.Separates t.badges := by
  intro A D E i _ _
  let w := E.withZoom t.badgeZoom
  have s : g.lib.Strong w :=
    (P.ready.library w).op.tensor (P.ready.ribbon w)
  exact s.mul_iso (cat_withZoom i t.badgeZoom) (Finset.Subset.refl _)

theorem chip_good {t : Tray} {c : Cell Badge} (f : c.Fits t.badges) (h : c.G ≠ ∅) :
    (g.chip t c).saw.Good (P.T.pull P.H).mass := by
  rw [P.mass]
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr h
  exact P.fuel.col _ ⟨t.badgeZoom, _, c, f, rfl⟩ _ ⟨_, ⟨Furnace.padIso _ hj⟩⟩

theorem shine (h : r.Sound) : Shine P.T (P.piece r) r.tray.badges := by
  have m := P.ready.on.mill h.names
  have b := P.base_ok h
  exact ⟨m.valid, P.sep _, P.mass.symm ▸ m.light, P.strict,
    b.quotient P.strict m.valid.book, b.independent⟩

theorem polish (h : r.Sound) :
    Polish (m := g.unbaked r.tray) (r := g.back) P.T g.rank (P.piece r) r.tray.badges where
  toShine := P.shine h
  laid := inlaid _ _ (P.initial r)
  write := P.write
  saw := P.chip_good

theorem bright [FurnaceKit] (h : r.Sound) : Bright P.T (P.piece r) r.tray.badges :=
  (P.polish h).bright

end Pen

end Foundry

end OAI.NumberTheory.Langlands.LatticeModifications
