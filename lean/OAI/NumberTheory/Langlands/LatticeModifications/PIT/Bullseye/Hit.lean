module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bullseye
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Office.Closeup
public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Thread.Casing
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wisp.Glint
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus.Plate

/-!
# Stencil cuff from closeup
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bullseye

open scoped Ac
open Probe Filter

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {x : Bullseye M D ι}
    {m n : x.Copy} [Serre.Available.{0}]
    {L : Lab ι} {b c : ℕ} {r u v : ℝ}
    {σ : Type} [Fintype σ] {d : σ → ℕ}
    {a : Abacus M D (Line ℚ d)} {s : Lab.Stencil σ ι}

variable (z : Office.Closeup m.office n.office x.st x.head r)
    [SwitchgearAPI]
    (p : Print m L b) (q : Print n L c)
    (w : a.Valid m.bill s u (.id _)) (y : a.Valid n.bill s v (.id _))

abbrev line (a : Abacus M D (Line ℚ d)) :
    (a.roll n.bill).Thread ((a.roll m.bill).post z.F.inRoll) where
  app v t := z.down (a.plate m.bill v t)

include p w in
lemma lease : a.Leased m.bill (.id _) m.office :=
  SwitchgearAPI.leased p.sent p.exterior p.toProduction w.calibrated.toRuns w.toPlaced

omit [SwitchgearAPI] in
include p q w in
lemma atAperture {v t} (h : (a.roll m.bill).live v t) :
    Office.AtAperture m.office n.office x.st x.head (a.plate m.bill v t) := by
  have val := Abacus.Placed.valuable p.toSetup w.calibrated.accepts w.toPlaced
    p.sent.fluent.aboard.pad p.sent.fluent.heading (x := v) h
  exact ⟨val, p.sent.laws.rules val, q.sent.laws.rules val⟩

include p q w y in
lemma valid : (line (m := m) (n := n) z a).Valid where
  nat v _ _ f _ h _ k := (z.natural (atAperture p q w h) (atAperture p q w k) _
    ((lease p w).nav v f h k) ((lease q y).nav v f h k)).symm
  stroke e t _ h _ k := (z.natural (atAperture p q w h) (atAperture p q w k) _
    ((lease p w).stroke e t h k) ((lease q y).stroke e t h k)).symm

omit [SwitchgearAPI] [Fintype σ] in
include q in
lemma forms (k : n.office.Cleat) (v : n.bill.seeds.Obj) :
    ∃ e : n.bill.seeds.edge v v, ∀ t, k.Forms x.st (a.stroke n.bill e t) := by
  let w : Wisp M := fun i => k.sun.act i (n.office.mask i)
  obtain ⟨e,h⟩ := w.spell q.guardAny x.head.eff v
  refine ⟨e, fun t => .of_forall fun i => ?_⟩
  have g : w.Gleam (a.stroke n.bill e t) := (h.wl _).wr _
  rw [Viewer.map, MX.glow, MX.fire, MX.val, g.fire, Wisp.arr]
  exact k.acts i _

include p q w y in
lemma casing (high : ∀ v, ∀ᶠ t in probeHigh d, (a.roll n.bill).live v t) :
    (line (m := m) (n := n) z a).Casing where
  valid := valid z p q w y
  high := high
  high' := high
  wrapped v := by
    obtain ⟨e,E⟩ := forms (a := a) q z.first v
    obtain ⟨f,F⟩ := forms (a := a) q z.excess v
    refine ⟨e, f, (high v).mono fun t h => z.cuffs (atAperture p q w h) _ _
      ((lease q y).stroke e t h h) ((lease q y).stroke f t h h) (E t) (F t)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bullseye
