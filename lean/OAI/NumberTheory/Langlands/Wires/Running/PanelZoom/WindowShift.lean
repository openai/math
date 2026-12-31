module

public import OAI.NumberTheory.Langlands.Wires.Running.WindowActive
import OAI.NumberTheory.Langlands.Wires.Free
import OAI.NumberTheory.Langlands.AFExact

/-!
# Widening and the passive action on a window

The square comparing the passive action before and after widening.
Specified on all panes (in particular, on full windows).
Natural in arrows, including passive.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Wires.Running.PanelZoom

open Depths Win Mor
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Depths C] [Measured C]
    {W : Wires N C} [W.Rich] {S : Store} {r : W.Running S}
    {d w : ℝ} (z : r.PanelZoom w) (y : r.PanelZoom d) (h : d ≤ w)

variable (U : N)

/-- Glue the comparison on panels to all modules. -/
private lemma glue :
    ∃ η : AI ((widen h).seq (z.act.right U)) ((y.act.right U).seq (widen h)),
      ∀ X, (η.app (W.panel d X)).hom ≫ₐ
        (widen h).map (y.panel X U).hom = (z.pane h X U).hom := by
  let F := (widen h (C:=C)).seq (z.act.right U)
  let G := (y.act.right U).seq (widen h)
  let i (X : N) : IsoA (F (W.panel d X)) (W.pane h (X ⊗ₒ U)) := z.pane h X U
  let j (X : N) : IsoA (G (W.panel d X)) (W.pane h (X ⊗ₒ U)) :=
    (widen h).iso (y.panel X U)
  let a (X : N) := (i X).trans (j X).symm
  have e (X : N) : (a X).hom ≫ₐ (j X).hom = (i X).hom := by
    rw [show (a X).hom = _ ≫ₐ _ from rfl, seq_assoc]; simp
  have nat ⦃X Y⦄ (f : Mor (W.panel d X) (W.panel d Y)) :
      F.map f ≫ₐ (a Y).hom = (a X).hom ≫ₐ G.map f := by
    obtain ⟨g, rfl⟩ : ∃ g : W.Mat X Y, W.paneCoeff le_rfl g = f :=
      W.win_full d (X := W.wire X) (Y := W.wire Y) (incl.map f)
    have k : G.map (W.paneCoeff le_rfl g) ≫ₐ (j Y).hom =
        (j X).hom ≫ₐ W.paneCoeff h (r.active.wr g U) := by
      have := congrArg (widen h).map (y.panel_wr g U)
      rw [AF.map_seq, AF.map_seq] at this
      exact this
    apply (j Y).hom_monic.cancel.mp
    rw [seq_assoc, e, seq_assoc, k, ← seq_assoc, e]
    exact z.pane_wr h g U
  have hF : F.Exact := (widen_exact C h).seq (z.scales U).exact
  have hG : G.Exact := (y.scales U).exact.seq (widen_exact C h)
  obtain ⟨η, hη⟩ := (W.panel_covers d).extend_iso hF.rightExact hG.rightExact a nat
  exact ⟨η, fun X => (hη X).symm ▸ e X⟩

public def square :
    AI ((widen h).seq (z.act.right U)) ((y.act.right U).seq (widen h)) :=
  (glue z y h U).choose

/-- Its component, written at convenient types. -/
@[expose] public def lift (M : Win C d) :
    IsoA ((z.act.right U) (widen h M)) (widen h ((y.act.right U) M)) :=
  (z.square y h U).app M

public theorem lift_nat {A B} (f : Mor A B) :
    (z.act.right U).map ((widen h).map f) ≫ₐ (z.lift y h U B).hom =
      (z.lift y h U A).hom ≫ₐ (widen h).map ((y.act.right U).map f) :=
  (z.square y h U).natural f

public theorem lift_panel (X : N) :
    (z.lift y h U (W.panel d X)).hom ≫ₐ
        (widen h).map (y.panel X U).hom = (z.pane h X U).hom :=
  (glue z y h U).choose_spec X

public theorem lift_natural {U V : N} (f : Mor U V) (M : Win C d) :
    (z.act.rightAT f).app (widen h M) ≫ₐ (z.lift y h V M).hom =
      (z.lift y h U M).hom ≫ₐ (widen h).map ((y.act.rightAT f).app M) := by
  suffices ((z.act.rightAT f).pre (widen h)).seq (z.square y h V).hom =
      (z.square y h U).hom.seq ((y.act.rightAT f).post (widen h)) from
    congrArg (fun a => a.app M) this
  apply (W.panel_covers d).ext ((widen_exact C h).seq (z.scales U).exact).rightExact
  intro X
  let A := W.panel d X
  change (z.act.rightAT f).app (widen h A) ≫ₐ (z.lift y h V A).hom =
      (z.lift y h U A).hom ≫ₐ (widen h).map ((y.act.rightAT f).app A)
  apply ((widen_exact C h).map_monic (y.panel X V).hom_monic).cancel.mp
  dsimp only [A]
  rw [seq_assoc, lift_panel, seq_assoc, ← AF.map_seq, panel_wl,
    AF.map_seq, ← seq_assoc, lift_panel]
  exact z.pane_wl h X f

public theorem pane_down_more {a : ℝ} (k : a ≤ d) (X : N) :
    (z.act.right U).map (W.paneDown h k X) ≫ₐ (z.pane (k.trans h) X U).hom =
        (z.pane h X U).hom ≫ₐ W.paneDown h k _ := by
  apply ((z.scales U).exact.map_epic (W.paneDown_epic le_rfl h X)).cancel.mp
  rw [← seq_assoc, ← AF.map_seq, paneDown_seq, pane_down,
    ← seq_assoc, pane_down, seq_assoc, paneDown_seq]

public theorem lift_pane {a : ℝ} (k : a ≤ d) (X : N) :
    (z.lift y h U (W.pane k X)).hom ≫ₐ
        (widen h).map (y.pane k X U).hom = (z.pane (k.trans h) X U).hom := by
  apply ((z.scales U).exact.map_epic ((widen_exact C h).map_epic
    (W.paneDown_epic le_rfl k X))).cancel.mp
  rw [← seq_assoc, lift_nat, seq_assoc, ← AF.map_seq, pane_down, AF.map_seq,
    ← seq_assoc, lift_panel]
  exact (z.pane_down_more h U k X).symm

end OAI.NumberTheory.Langlands.Wires.Running.PanelZoom
