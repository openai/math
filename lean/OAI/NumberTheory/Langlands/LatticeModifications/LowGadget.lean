module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Gadget
public import OAI.NumberTheory.Langlands.Porthole.Core
public import OAI.NumberTheory.Langlands.Quiet
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Passive observation of integral-section windows

Palets give portholes. Gadgets additionally give quietness (the cylinder
naturality condition holds even for active arrows), so can be saturated:
all arrows at this window can serve as passive ones.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
universe u

variable {N C : Ac.{u}} [Tensor N] [Abel C] [Measured C]

namespace Palet

/-- Cylinders as porthole. -/
def port (G : Palet N C) : Porthole G.ev where
  ten := {
    cyl Y _ A := G.wr A Y
    cyl_top _ _ := G.wr_top
    cyl_bot _ _ := G.wr_bot
    cyl_sup _ _ _ _ := G.wr_sup ..
    cyl_inf _ _ _ _ := G.wr_inf ..
    cyl_map _ _ _ _ _ := (G.map_wr ..).symm
    cyl_pre _ _ _ _ _ := G.comap_wr ..
    cyl_nat _ _ := G.post ..
    cyl_assoc := G.assoc
    cyl_unit A := (G.runit A).eq
  }
  W := G.W
  pos := G.pos
  unit := by rw [G.len_ev, G.unit_rank, mul_one]
  sz A Y := by rw [G.len_ev, mul_div_cancel_left₀ _ G.pos.ne']; exact G.sz A Y

theorem port_rank (G : Palet N C) (X : N) :
    G.port.rank X = G.rank X := by
  unfold Porthole.rank
  rw [G.len_ev]
  exact mul_div_cancel_left₀ _ G.pos.ne'

end Palet

namespace Gadget

open CategoryTheory.Langlands

variable [TauDepth C] [SemTensor C] [ProfileTensor C] (G : Gadget N C)
    {X X' Y Y' : N}

/-- Port active whiskering is actual tensoring. -/
theorem mul_wr (f : Mor (G.ev X) (G.ev X')) (Y : N) :
    (G.ev.mul X Y).hom ≫ₐ G.c.port.active.wr f Y =
      f ▷ₐ G.ev Y ≫ₐ (G.ev.mul X' Y).hom := by
  let F := G.ev.toAF
  let r := tRight (G.ev Y)
  let t : AT (F.seq r) ((tRight Y).seq F) :=
    ⟨fun X => (G.ev.mul X Y).hom, fun g => by
      simpa only [AF.map_aid] using! G.ev.mul_nat g (aid Y)⟩
  have h : (F.seq r).graphSb (r.map f) = r.sub (F.graphSb f) := by
    rw [AF.graphSb_eq_range, AF.graphSb_eq_range,
      (tRight_rightExact _).sub_range, AF.map_add, AF.map_seq]
    rfl
  symm
  refine t.natural_of_graph (X := X) (Y := X') (f := r.map f) ?_
  let T : TensorPP F.pp.toRawPP := G.c.port.ten
  rw [h]
  change ((G.ev.mul _ _).hom.push _) ≤ ((tRight Y).seq F).graphSb (T.active.wr f Y)
  rw [← T.cyl_graph]
  change _ ≤ G.rectangle (F.graphSb f) ⊤
  rw [rectangle, Sb.tensor_top]

theorem mul_wl (g : Mor (G.ev Y) (G.ev Y')) (X : N) :
    (G.ev.mul X Y).hom ≫ₐ G.c.port.active.wl X g =
      G.ev X ◁ₐ g ≫ₐ (G.ev.mul X Y').hom := by
  have h (X Y : N) :
      (G.ev.mul X Y).hom ≫ₐ G.c.ev.map (tBraid X Y).hom =
        (tBraid _ _).hom ≫ₐ (G.ev.mul Y X).hom := G.ev.braid ..
  have hm : (G.c.ev.map (tBraid X Y').hom).Monic := (G.ev.iso _).hom_monic
  apply hm.cancel.mp
  rw [Mor.seq_assoc, Active.wl_braid, Mor.seq_assoc, raₐ% h, mul_wr, h, raₐ% tBraid_nat]

theorem mul_act (f : Mor (G.ev X) (G.ev X')) (g : Mor (G.ev Y) (G.ev Y')) :
    f ⊗ₐ g ≫ₐ (G.ev.mul X' Y').hom =
      (G.ev.mul X Y).hom ≫ₐ G.c.port.active.map f g := by
  rw [Active.map, raₐ% mul_wr, mul_wl, ← Mor.seq_assoc, wr_seq_wl]

theorem push_rectangle (f : Mor (G.ev X) (G.ev X')) (g : Mor (G.ev Y) (G.ev Y'))
    (A : Sb (G.ev X)) (B : Sb (G.ev Y)) :
    (G.c.port.active.map f g).push (G.rectangle A B) =
      G.rectangle (f.push A) (g.push B) := by
  rw [rectangle, rectangle, ← Mor.seq_push, ← mul_act, Mor.seq_push, Sb.push_tensor]

theorem quiet : G.c.port.ten.Quiet := by
  intro X Y Y' A g
  change (G.c.port.active.wl X g).push (G.rectangle A ⊤) ≤ G.rectangle A ⊤
  rw [← Active.aid_map, G.push_rectangle, Mor.aid_push]
  exact G.rect_mono le_rfl le_top

/-- Make all arrows passive. -/
def fill : Gadget G.quiet.stored.center C where
  rank X := G.rank (G.quiet.stored.orig X)
  isRank := {
    nonneg _ := G.isRank.nonneg _
    bip _ _ := G.isRank.bip _ _
    tensor _ _ := G.isRank.tensor _ _
    iso {X Y} e := by
      apply mul_left_cancel₀ G.pos.ne'
      rw [← G.len_ev, ← G.len_ev]
      exact (len C).iso (G.quiet.stored.out.iso e)
  }
  unit_rank := G.unit_rank
  W := G.W
  pos := G.pos
  ev := {
    toAF := G.quiet.stored.out
    mul X Y := G.ev.mul (G.quiet.stored.orig X) (G.quiet.stored.orig Y)
    mul_nat f g := G.mul_act (G.quiet.stored.coeArrow f) (G.quiet.stored.coeArrow g)
    assoc X Y Z := G.ev.assoc (G.quiet.stored.orig X) (G.quiet.stored.orig Y)
      (G.quiet.stored.orig Z)
    braid _ _ := G.ev.braid _ _
  }
  killed _ := G.killed _
  h _ := G.h _

theorem fill_full : G.fill.ev.Full := G.quiet.out_full
theorem fill_faithful : G.fill.ev.Faithful := G.quiet.stored.faithful

end Gadget
end OAI.NumberTheory.Langlands.LatticeModifications
