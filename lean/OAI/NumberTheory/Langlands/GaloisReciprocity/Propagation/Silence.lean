module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Alarm
public import OAI.NumberTheory.Langlands.PNT.PNTSharpChebotarev
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Result
import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Batches
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Dot
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets.Harbor
import OAI.NumberTheory.Langlands.LFieldGroup

/-! # Armed harbor silences alarms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation

open WeightMonodromy Incidence Packets Restr _root_.Filter

theorem quiet_core [PNT.SharpChebotarev] (hr : RestrictionThm) (clash : Clash) :
    Quiet := by
  classical
  intro S
  obtain ⟨t, good⟩ := eventually_atTop.mp (get_harbor hr (Alarm.places S).finite_toSet)
  refine ⟨t, ?_⟩
  rintro a rfl
  by_contra! big
  let Ω := Code.Ω a.d.Y a.d.m
  have rate : 0 < Code.rate a.d.m := inv_pos.mpr (a.mPos.trans_le (log_k _))
  obtain ⟨h⟩ := good _ big _ a.sq _ a.unram a.root (Ω × Book.Pad Ω) _ rate
  obtain ⟨i, _, _⟩ := h.armed.coords
  have l := h.armed.live rfl a.scale_valid
  obtain ⟨b, _, hb⟩ := l.floor
  have wx := width_single i a.scale.H
  obtain ⟨u, hu⟩ := a.sample
  let P := h.normal ((l.size wx hb).trans a.vol)
  have full : RegularSet a.d.K a.p.R Finset.univ := by
    refine ⟨⊥, bot_le, ?_, by simp⟩
    rw [GField.toLField_bot, LField.d_bot, Nat.cast_one]
    linarith [a.p.large]
  let r : a.Loom P.X := {
    P := h.venue.route a.scale
    eqn := rfl
    reg := RegularSet a.d.K a.p.R
    regular := l.regular
    screen := l.screen
    law := l.law wx hb
    full, u, sample := hu
    V := _
    A := _
  }
  exact a.impossible clash P r.packet

