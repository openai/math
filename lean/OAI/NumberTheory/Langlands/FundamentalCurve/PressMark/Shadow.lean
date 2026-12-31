module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PressMark.Card
public import OAI.NumberTheory.Langlands.FundamentalCurve.Weather
import OAI.NumberTheory.Langlands.Degree.CapacityRecovery
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.FundamentalCurve.Wisps

/-! # Section limit via capacity -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.PressMark

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {W : WireClass R}
    {l : t.Label G} {s : Sample P G}

open Jet

variable (h : Weather l s)
include h

private theorem broad {b w} (hb : l.Regular b) (hw : b.mass < w) : l.slots.OK w b :=
  ⟨h.firm _ hb, .inl hw⟩

variable {X : R.Bundle} {Y : X.Cut} {b : Profile G} {w : ℝ}

private theorem shadow_le (ok : l.slots.OK w b) (hw : b.mass < w) (hy : s.Core X Y) :
    shadow l s b X Y w ≤ l.seedJet s w b X Y := by
  have d := h.here.lamp.est
  have hp : (Port.tape (L := L)).Broad w b := hw
  have e := (d.lift hp.fits).image_le hy (b.mass_nonneg.trans hw.le)
  have i : X.gen ◁ₐ Port.tape.evG t w = aid (X.gen ⊗ₒ (t.T w).gen) := by
    change X.gen ◁ₐ (t.T w).map (t.T w) (aid _) = _
    rw [Bundle.map_aid]
    simp
  unfold baseImage at e
  erw [i, Mor.aid_push, ← d.port_pull ok hp hy] at e
  exact Mor.push_le_iff.mpr (le_trans le_sup_left e)

private theorem rank_shadow (ok : l.slots.OK w b) (hw : b.mass < w) (hy : s.Core X Y) :
    rk (shadow l s b X Y w) =
      t.mult * X.degree.capacity Y w - t.mult * X.degree.capacity Y (w - b.mass) := by
  have pos := b.mass_nonneg.trans hw.le
  have hp : (Port.tape (L := L)).Broad w b := hw
  apply eq_sub_of_add_eq
  erw [← h.sec.rk_prior pos hy, ← h.sec.rk_sections pos hy]
  have e := (len R.G).sb_push_add (X.gen ◁ₐ l.portG .tape w b)
    ((jetSource l).sections s w X Y)
  rw [h.here.lamp.est.kernel ok hp] at e
  exact e

private theorem limit (hb : l.Regular b) (hy : s.Code X Y) :
    Tendsto (fun w => dist (shadow l s b X Y w) (l.seedJet s w b X Y)) atTop (𝓝 0) := by
  have td := X.degree.tendsto_capacity_sub Y
  have e : X.degree Y = ↑(R.deg (X.sat Y).obj) := hy.2.d_eq
  rw [e, EReal.tendsto_coe] at td
  have u : Tendsto (fun w => w - b.mass) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-b.mass) tendsto_id
  have p := ((td.comp u).sub td).const_mul t.mult
  rw [sub_self, mul_zero] at p
  apply p.congr'
  filter_upwards [eventually_gt_atTop b.mass] with w hw
  have ok := broad h hb hw
  change _ = rdist (shadow l s b X Y w) (l.seedJet s w b X Y)
  erw [rdist_of_le (shadow_le h ok hw hy.core), h.here.lamp.est.seed_rank ok hy.core,
    rank_shadow h ok hw hy.core]
  rw [Function.comp_apply]
  ring

theorem seeds : Seeds l s where
  valid := h.here.lamp.est.ambient.valid
  broad := broad h
  incl o w _ _ y := shadow_le h o w y.core
  limit hb _ _ hy := limit h hb hy
  box B {w b} ok le X Y hy := by
    have d := h.here.lamp.est
    have hp : (Port.slot B).Broad w b := le
    apply (d.epic ok hp X).pull_injective
    rw [d.port_pull ok hp hy]
    erw [Mor.pull_push, d.kernel ok hp]
    exact ((d.lift (show (Port.slot B).Fits w B.profile from le_rfl)).restrict hy le).symm
  rad {b w u p} ok hp hw := by
    have d := h.here.lamp.est
    refine ⟨?_, fun X Y y => d.seed_rad ok y hp hw⟩
    rw [(len_faithful _).isIso_iff, (len _).rk_monic
      ((Bundle.monic_map_iff _ _ _).mpr (d.valid.rad_monic hp ok hw))]
    exact ⟨rfl, (d.valid.rank ok).trans (d.valid.rank (d.valid.mono ok hw)).symm⟩
  thin {X Y} hy ε he := by
    have d := h.here.lamp.est
    obtain ⟨U,hu,k,hk,H⟩ := d.skein h.toSetup hy (half_pos he)
    refine ⟨U,hu,k,hk,?_⟩
    intro w a b z ok bw sk
    rw [d.dist_grade ok bw hy (h.opt.rk_act hy z)]
    linarith only [H ok.le bw.le (s.act X z Y) {z} (Set.finite_singleton z) (by simp)
      (skein_singleton sk)]

end OAI.NumberTheory.Langlands.FundamentalCurve.PressMark
