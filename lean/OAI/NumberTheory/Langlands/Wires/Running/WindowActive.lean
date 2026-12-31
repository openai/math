module

public import OAI.NumberTheory.Langlands.Wires.Window
public import OAI.NumberTheory.Langlands.Wires.RunningPeriod
import OAI.NumberTheory.Langlands.Wires.WindowPeriod
import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.Length.H
import OAI.NumberTheory.Langlands.ExactA.CokIsoSquare
import OAI.NumberTheory.Langlands.Active.ActiveBasic
public import OAI.NumberTheory.Langlands.Zoom
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! # Active wires in fixed windows -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Wires.Running

open Depths Win
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Depths C] [Measured C]
    {W : Wires N C} {S : Store} (r : W.Running S) (w : ℝ)

def panelActive : Active (W.panel w) :=
  { (r.activeAt w) with }

def panelStored : Stored S (r.panelActive w) :=
  { (r.storedAt w) with
    inner' := by
      intro R ht m hm
      obtain ⟨i, h, g⟩ := (r.storedAt w).inner' ht hm
      exact ⟨⟨i.hom, i.inv, i.hom_inv, i.inv_hom⟩, h, g⟩ }

theorem rk_panel_wr {X Y} (f : Mor (W.panel w X) (W.panel w Y)) (Z : N) :
    (len _).rk ((r.panelActive w).wr f Z) = (len _).rk f * W.rank Z := by
  have h : (incl (w:=w) (C:=C)).Scales 1 :=
    AF.scales_one_iff.mpr ⟨incl_exact C w, incl_len⟩
  rw [← h.rk_eq, ← h.rk_eq f]
  exact r.rk_wr (X:=X) (Y:=Y) (incl.map f) Z

abbrev PanelZoom := (r.panelActive w).Zoom W.rank

theorem panelZoom_nonempty [W.Rich] [ZoomKit] : Nonempty (r.PanelZoom w) :=
  ZoomKit.exists_zoom _ _ (W.panel_covers w) W.rank_nonneg (r.rk_panel_wr w)


namespace PanelZoom

variable {r w} (z : r.PanelZoom w)
    {X Y : N} {d : ℝ} (h : d ≤ w)

abbrev panel (X U : N) :
    IsoA (z.act (W.panel w X) U) (W.panel w (X ⊗ₒ U)) :=
  z.zip.move X U

theorem panel_wr (f : W.Mat X Y) (U : N) :
    (z.act.right U).map (W.paneCoeff le_rfl f) ≫ₐ (z.panel Y U).hom =
      (z.panel X U).hom ≫ₐ W.paneCoeff le_rfl (r.active.wr f U) := by
  have eq : W.paneCoeff (le_refl w) (r.active.wr f U) =
      (r.panelActive w).wr (W.paneCoeff le_rfl f) U :=
    r.coeff_wr ..
  rw [eq]
  exact z.wr ..

variable [W.Rich]

theorem exists_pane (X U : N) :
    ∃ i : IsoA (z.act (W.pane h X) U) (W.pane h (X ⊗ₒ U)),
      (z.act.right U).map (W.paneDown le_rfl h X) ≫ₐ i.hom =
        (z.panel X U).hom ≫ₐ W.paneDown le_rfl h _ := by
  obtain ⟨f, hf⟩ := W.exists_period X d
  obtain ⟨a, b⟩ := (z.scales U).exact.rightExact (hf.pane_exact le_rfl h)
    (W.paneDown_epic _ _ _)
  exact ⟨_, a.cokIso_hom ((hf.wr r U).pane_exact le_rfl h)
    b (W.paneDown_epic _ _ _) _ _ (z.panel_wr f U)⟩

def pane (X U : N) :
    IsoA (z.act (W.pane h X) U) (W.pane h (X ⊗ₒ U)) :=
  (z.exists_pane h X U).choose

theorem pane_down (X U : N) :
    (z.act.right U).map (W.paneDown le_rfl h X) ≫ₐ (z.pane h X U).hom =
        (z.panel X U).hom ≫ₐ W.paneDown le_rfl h _ :=
  (z.exists_pane h X U).choose_spec

theorem pane_wr (f : W.Mat X Y) (U : N) :
    (z.act.right U).map (W.paneCoeff h f) ≫ₐ (z.pane h Y U).hom =
      (z.pane h X U).hom ≫ₐ W.paneCoeff h (r.active.wr f U) := by
  apply ((z.scales U).exact.rightExact.map_epic (W.paneDown_epic le_rfl h X)).cancel.mp
  rw [← Mor.seq_assoc, ← AF.map_seq, ← paneCoeff_down, AF.map_seq, Mor.seq_assoc,
    pane_down, ← Mor.seq_assoc, z.panel_wr, Mor.seq_assoc, paneCoeff_down,
    ← Mor.seq_assoc, ← pane_down, Mor.seq_assoc]

omit [W.Rich] in
theorem panel_wl (X : N) {U V : N} (g : Mor U V) :
    (z.act.rightAT g).app (W.panel w X) ≫ₐ (z.panel X V).hom =
      (z.panel X U).hom ≫ₐ (W.panel w).map (X ◁ₐ g) := by
  have e := z.zip.natural (aid X) g
  rw [AF.map_aid] at e
  exact e

theorem pane_wl (X : N) {U V : N} (g : Mor U V) :
    (z.act.rightAT g).app (W.pane h X) ≫ₐ (z.pane h X V).hom =
      (z.pane h X U).hom ≫ₐ (W.pane h).map (X ◁ₐ g) := by
  apply ((z.scales U).exact.rightExact.map_epic (W.paneDown_epic le_rfl h X)).cancel.mp
  have e := W.paneCoeff_down le_rfl h (W.wire.map (X ◁ₐ g))
  rw [paneCoeff_wire, paneCoeff_wire] at e
  rw [← Mor.seq_assoc, AT.natural, Mor.seq_assoc, pane_down,
    ← Mor.seq_assoc, panel_wl, Mor.seq_assoc, e, ← Mor.seq_assoc,
    ← pane_down, Mor.seq_assoc]


variable {A B A' B' : Win C w} {t : ℝ}

def At (f : Mor A B) (t : ℝ) : Prop :=
  (incl.map f).range = D t (incl B)

variable {f : Mor A B} {f' : Mor A' B'}

omit [Measured C] in
theorem At.seq (hf : At f t) {p : Mor B B'} (hp : p.Epic) : At (f ≫ₐ p) t := by
  rw [At, AF.map_seq, Mor.range_seq, hf]
  exact push_D t ((incl_exact C w).map_epic hp)

omit [Measured C] in
theorem At.forward (hf : At f t) {a : Mor A A'} {b : Mor B B'}
    (ha : a.Epic) (hb : b.Epic) (e : f ≫ₐ b = a ≫ₐ f') :
    At f' t := by
  have := hf.seq hb
  rw [e, At, AF.map_seq, ((incl_exact C w).map_epic ha).range_seq] at this
  exact this

omit [Measured C] in
theorem At.iso (hf' : At f' t) (a : IsoA A A') (b : IsoA B B')
    (e : f ≫ₐ b.hom = a.hom ≫ₐ f') : At f t :=
  hf'.forward a.symm.hom_epic b.symm.hom_epic <| by
    change f' ≫ₐ b.inv = a.inv ≫ₐ f
    apply a.hom_epic.cancel.mp
    rw [← Mor.seq_assoc, ← e, Mor.seq_assoc, b.hom_inv, Mor.seq_aid,
      ← Mor.seq_assoc, a.hom_inv, Mor.aid_seq]

theorem At.rk (hf : At f t) :
    (len _).rk f = len _ B - (len C).h (incl B) t := by
  have k : (incl (w:=w) (C:=C)).Scales 1 :=
    AF.scales_one_iff.mpr ⟨incl_exact C w, incl_len⟩
  rw [← k.rk_eq, Length.rk, hf, (len C).sb_D, incl_len]

omit [W.Rich] [Tensor N] in
theorem at_coeff {g : W.Mat X Y} (hg : W.Period g t) :
    At (W.paneCoeff (le_refl w) g) t :=
  hg.range w

theorem h_scale (U : N) (M : Win C w) (t : ℝ) :
    (len C).h (incl (z.act M U)) t =
      W.rank U * (len C).h (incl M) t := by
  obtain ⟨X, p, hp⟩ := W.panel_covers w M
  obtain ⟨g, hg⟩ := W.exists_period X t
  have h : At ((z.act.right U).map (W.paneCoeff le_rfl g ≫ₐ p)) t := by
    rw [AF.map_seq]
    exact ((at_coeff (hg.wr r U)).iso _ _ (z.panel_wr g U)).seq
      ((z.scales U).exact.map_epic hp)
  have he := h.rk
  rw [(z.scales U).rk_mul, ((at_coeff hg).seq hp).rk, (z.scales U).len_mul, mul_sub] at he
  exact (sub_right_inj.mp he).symm

variable {U V : N} {g : Mor U V}

theorem at_action (hg : W.Period (W.wire.map g) t) (M : Win C w) :
    At ((z.act.rightAT g).app M) t := by
  obtain ⟨X, p, hp⟩ := W.panel_covers w M
  have hx := at_coeff (w := w) (hg.wl r X)
  rw [Active.wl_passive, paneCoeff_wire] at hx
  exact (hx.iso _ _ (z.panel_wl X g)).forward
    ((z.scales U).exact.map_epic hp) ((z.scales V).exact.map_epic hp)
    ((z.act.rightAT g).natural p).symm

theorem rk_action (hg : W.Period (W.wire.map g) t) (M : Win C w) :
    (len _).rk ((z.act.rightAT g).app M) =
      W.rank V * (len _ M - (len C).h (incl M) t) := by
  rw [(z.at_action hg M).rk, (z.scales V).len_mul, mul_sub]
  exact congrArg (_ - ·) (z.h_scale V M t)

theorem ker_coker_action (hg : W.Period (W.wire.map g) t) (M : Win C w) :
    len _ ((z.act.rightAT g).app M).ker.obj = W.rank V * (len C).h (incl M) t ∧
    len _ ((z.act.rightAT g).app M).range.quot = W.rank V * (len C).h (incl M) t := by
  have a := (len _).ker_add_rk ((z.act.rightAT g).app M)
  have b := (len _).add ((z.act.rightAT g).app M).range.short
  change _ = (len _).rk _ + _ at b
  rw [(z.scales U).len_mul, z.rk_action hg, hg.rank] at a
  rw [(z.scales V).len_mul, z.rk_action hg] at b
  rw [Length.sb] at a
  constructor <;> linarith only [a, b]

theorem action_zero (hg : W.Period (W.wire.map g) t) (hV : 0 < W.rank V)
    (M : Win C w) :
    (z.act.rightAT g).app M = 0 ↔ Killed t (incl M) := by
  rw [← (len_faithful _).rk_eq_zero, z.rk_action hg, mul_eq_zero,
    or_iff_right hV.ne', sub_eq_zero, eq_comm, ← len_h_eq_iff, incl_len]

end PanelZoom
end OAI.NumberTheory.Langlands.Wires.Running
