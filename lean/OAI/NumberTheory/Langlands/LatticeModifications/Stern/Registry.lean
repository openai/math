module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Projector
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Hood
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw

import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Flow
import OAI.NumberTheory.Langlands.AbelSbBasic

/-! # Activating the high tests from Backed and a stereoscope -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

open _root_.CategoryTheory DG Lab Probe _root_.Filter
open Supply PIT Emission Oriel XP
open scoped Ac

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {c : Seal.Mode}
  {w : (x.scene U F m).seed.Obj}

-- Composite packets.
set_option backward.isDefEq.lazyProjDelta false

namespace Eyed

variable (e : Eyed U F m c w)
  (bal : ∀ i, (x.lamp m i).Balanced)

include bal

private theorem tie {A B : ∀ i, Sb (e.vault.rep i)}
    (s : Both (m.station U F) (p := x.lamp m) A B) :
    (step x U).sub e.vault A = (step x U).sub e.vault B :=
  le_antisymm (step_subtle _ _ bal s.1) (step_subtle _ _ bal s.2)

private theorem of_reckoning
    (k : Reckoning (m.station U F) (x.lamp m) e.qty e.rcp) :
    e.Rates where
  toRatesHere := crumb_rates _ bal k
  push P {τ} h := (e.tie bal (k.push P h)).trans
    ((step x U).sub_push e.vault e.vault (fun i => (τ i).app _) (P.claim e.rcp))
  ker {τ} h := by
    have bot : e.claim ⊥ = ⊥ := (e.tie bal k.bot).trans ((step x U).sub_bot _)
    have a : e.claim ((⊥ : Paint x m).pull τ) = (e.scalar τ).pull (e.claim ⊥) :=
      (e.tie bal (k.pull ⊥ h)).trans
        ((step x U).sub_pull e.vault e.vault (fun i => (τ i).app _) ((⊥ : Paint x m).claim e.rcp))
    rw [a, bot, Mor.pull_bot]
end Eyed

variable {t : Narrow x} {a : ℚ} {b s} (hb : t.Backed U F a m b s)

variable [CastLaw] [Service] [OpenWater] [HarborCore]

include hb in
private theorem rates (e : Eyed U F m c w) : e.Rates := by
  have k := hb.choose_spec
  have z := (xray_bino hb.life.polished.toStocked
    (show BareLive e.p a w 0 from live_zero k.lit.pos e.live)).paid
  exact e.of_reckoning k.age.lamp (HarborCore.reckon k.aboard.sail.anchor z.swarm e.valid)

variable [MonocleAPI] [CanvasLaw] [DayLaw]
include hb

theorem tests (c w) :
    ∀ᶠ q in upper F, ∀ p : (bare x U F m).test.Packet,
      (port U F m w p).tag.width = q → ∃ e : Eyed U F m c w, e.p = p := by
  have pr := hb.choose_spec.age.polished.toProduction
  have g := (bare x U F m).studio.heart.master.toGood
  filter_upwards [upper_white F] with q h p hp
  subst q
  exact ⟨viewer g (pr.valid.sightline c g).some (witnessSlot hb h), rfl⟩

variable [HoodAPI]

theorem alive (c w) :
    ∀ᶠ q in upper F, ∃ e : Eyed U F m c w, e.qty = q ∧
      (bare x U F m).test.rank e.p = 1 := by
  obtain ⟨_,_,_,k,surj,-⟩ := (HoodAPI.hood hb).wheel
  have pr := hb.choose_spec.age.polished.toProduction
  have wt : F.supports ((bare x U F m).grove.sheet w).tag.width :=
    (pr.toSetup.parcel w).approaches.supports
  filter_upwards [tests hb c w, upper_supports F] with q h u
  obtain ⟨i,hi⟩ := surj (F.pack q - F.pack ((bare x U F m).grove.sheet w).tag.width)
  have key : (port U F m w (k.cal.pencil.f.obj (bundle _ i))).tag.width = q := by
    rw [pencil_width, hi, _root_.map_sub, u.extend_pack, wt.extend_pack,
      add_comm, sub_add_cancel]
  obtain ⟨e,r⟩ := h _ key
  rw [←r] at key
  exact ⟨e, key, r.symm ▸ k.cal.pencil.rank i⟩

theorem buoy [Flight.OrbitAPI] (c w) : Buoy (x := x) U F m c w := by
  obtain ⟨_,_,_,k,-,grow⟩ := (HoodAPI.hood hb).wheel
  have pr := hb.choose_spec.age.polished.toProduction
  have g := (bare x U F m).studio.heart.master.toGood
  let D := flowing c w k.cal.pencil pr grow g (pr.valid.sightline c g).some
  exact ⟨reflects D (D.has_slot hb) (D.vivid _ _ pr k.covers) (fun _ hz =>
    ⟨_,_,pr.valid.shines c D.good D.pin hz (k.enters.maps hz)⟩), rates hb⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Stern
