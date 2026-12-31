module

import OAI.NumberTheory.Langlands.Profile.Pleat.Surround
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation.SeparationClips
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.GradeJet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.ExtendedDegreeAPI
public import OAI.NumberTheory.Langlands.SlotsSetup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.CommonPort
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Passing generic jet estimates to slots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (l : t.Label G) (s : Sample P G)

/-- Setup including ambient slots and jet degree estimates in the ports. -/
structure SlotEstimates : Prop extends ExtendedDegreeLaws l s where
  ambient : l.HasSlots
  setup : SlotSetup l s
  covers : ∀ f, Covered l f

theorem SlotSetup.covered [Ambient R] {l : t.Label G} {s} (h : SlotSetup l s) (f) : Covered l f := by
  obtain ⟨g,⟨hg,cg⟩,_,le⟩ := (h.separation.pleat h.tape h.label).envelope f (V := Set.univ) (by simp)
  obtain ⟨b,leg,hb,cb⟩ := h.cofinal g hg cg
  exact ⟨b,le.trans leg,hb,b,dist_self _,cb⟩

namespace SlotEstimates

open CategoryTheory.Langlands

variable {l s}
variable (h : SlotEstimates l s)
variable {p : Port L} {w : ℝ} {a b : Profile G} {C : R.Bundle} {Y Z : C.Cut}
include h

theorem valid : l.slots.Valid := h.ambient.valid.toValid

theorem rational (ok : l.slots.OK w b) (hp : p.Broad w b) :
    (p.S t w).Rational (p.F l w b) :=
  h.packet.rational hp.fits.valid (Tape.Label.SlotOK.toFirm ok).regular

theorem port_ker (ok : l.slots.OK w b) (hp : p.Broad w b) :
    (l.portG p w b).ker = p.F l w b := by
  unfold Tape.Label.portG
  rw [← Bundle.fiber_ker, h.ambient.portMap_ker _ ok hp, (h.rational ok hp).fiber_sat]

theorem epic (ok : l.slots.OK w b) (hp : p.Broad w b) (C : R.Bundle) :
    (C.gen ◁ₐ l.portG p w b).Epic :=
  (R.exact_leftG C.gen).map_epic (Bundle.epic_map _ _ (h.ambient.portMap_epic _ ok hp))

theorem kernel (ok : l.slots.OK w b) (hp : p.Broad w b) (C : R.Bundle) :
    (C.gen ◁ₐ l.portG p w b).ker = p.D l w b C :=
  ((R.exact_leftG C.gen).sub_ker _).symm.trans (congrArg _ (h.port_ker ok hp))

private theorem pullAux (ok : l.slots.OK w b) (hp : p.Broad w b) (hy : s.Core C Y) :
    (C.gen ◁ₐ l.portG p w b).pull ((C.gen ◁ₐ l.portG p w b).push (jet l s p w b C Y)) =
      jet l s p w b C Y := by
  rw [Mor.pull_push, h.kernel ok hp,
    sup_eq_left.mpr ((h.lift hp.fits).den_le hy)]

theorem square {q : Port L} (ok : l.slots.OK w b)
    (hp : p.Broad w b) (hq : q.Broad w b) (le : q ≤ p) :
    p.resG q t w ≫ₐ l.portG q w b = l.portG p w b := by
  unfold Port.resG Tape.Label.portG
  rw [Bundle.map_seq_map]
  congr 1
  cases p <;> cases q
  · simp [Port.res]
  · exact h.ambient.valid.ev_boxMap _ ok hq hp.fits.valid
  · exact False.elim le
  · exact h.ambient.valid.res_boxMap ok le hq

private theorem comparePorts {q : Port L} (ok : l.slots.OK w b)
    (hp : p.Broad w b) (hq : q.Broad w b) (le : q ≤ p) (hy : s.Core C Y) :
    (C.gen ◁ₐ l.portG p w b).push (jet l s p w b C Y) =
      (C.gen ◁ₐ l.portG q w b).push (jet l s q w b C Y) := by
  apply (h.epic ok hp C).pull_injective
  rw [h.pullAux ok hp hy, ← h.square ok hp hq le,
    wl_seq, Mor.seq_pull, h.pullAux ok hq hy, (h.lift hp.fits).res hy le hq.fits]

private theorem zeroPort (ok : l.slots.OK w 0) (hp : p.Broad w (0 : Profile G))
    (hy : s.Core C Y) :
    (C.gen ◁ₐ l.portG p w 0).push (jet l s p w 0 C Y) = ⊤ := by
  apply (h.epic ok hp C).pull_injective
  rw [h.pullAux ok hp hy, Mor.pull_top]
  have z := (h.lift hp.fits).den_le hy
  rwa [h.toGenericLaws.D_zero hp.fits.valid, top_le_iff] at z

theorem seed_push (ok : l.slots.OK w b) (hp : p.Broad w b) (hy : s.Core C Y) :
    l.seedJet s w b C Y = (C.gen ◁ₐ l.portG p w b).push (jet l s p w b C Y) := by
  have hq := Tape.Label.SlotOK.anyPort_broad ok
  by_cases hz : b = 0
  · subst b
    exact (h.zeroPort ok hq hy).trans (h.zeroPort ok hp hy).symm
  obtain ⟨_,hr,u,v⟩ := commonPort hz hq hp
  exact (h.comparePorts ok hq hr u hy).trans (h.comparePorts ok hp hr v hy).symm

theorem portJets : l.PortJets s := fun _ _ _ ok hp _ _ hy => h.seed_push ok hp hy

theorem port_pull (ok : l.slots.OK w b) (hp : p.Broad w b) (hy : s.Core C Y) :
    (C.gen ◁ₐ l.portG p w b).pull (l.seedJet s w b C Y) = jet l s p w b C Y := by
  rw [h.seed_push ok hp hy, h.pullAux ok hp hy]

theorem seed_inf (ok : l.slots.OK w b)
    (hy : s.Core C Y) (hz : s.Core C Z) (hinf : s.Core C (Y ⊓ Z)) :
    l.seedJet s w b C (Y ⊓ Z) = l.seedJet s w b C Y ⊓ l.seedJet s w b C Z := by
  obtain ⟨_,hp⟩ := Tape.Label.SlotOK.exists_port ok
  apply (h.epic ok hp C).pull_injective
  rw [h.port_pull ok hp hinf, Mor.pull_inf, h.port_pull ok hp hy, h.port_pull ok hp hz]
  exact h.toGenericLaws.inf hp.fits hy hz

theorem seed_pull (ok : l.slots.OK w b) (hy : s.Core C Y)
    {A : R.Bundle} {u} (hu : A.Integral C u) (hz : s.Core A (u.pull Y)) :
    l.seedJet s w b A (u.pull Y) =
      (u ▷ₐ (l.slots.slot w b).gen).pull (l.seedJet s w b C Y) := by
  obtain ⟨_,hp⟩ := Tape.Label.SlotOK.exists_port ok
  apply (h.epic ok hp A).pull_injective
  rw [h.port_pull ok hp hz, ← Mor.seq_pull, wl_seq_wr, ← wr_seq_wl, Mor.seq_pull,
    h.port_pull ok hp hy]
  exact h.toGenericLaws.pull hp.fits hy hz.neutral hu

theorem seed_cyl (ok : l.slots.OK w b) (hy : s.Core C Y)
    {A : R.Bundle} (ha : A.Neutral)
    (hz : s.Core (A.tensor C) ((tLeft A.gen).sub Y)) :
    l.seedJet s w b (A.tensor C) ((tLeft A.gen).sub Y) =
      (tAssoc A.gen C.gen (l.slots.slot w b).gen).hom.pull
        ((tLeft A.gen).sub (l.seedJet s w b C Y)) := by
  obtain ⟨p,hp⟩ := Tape.Label.SlotOK.exists_port ok
  apply (h.epic ok hp (A.tensor C)).pull_injective
  erw [h.port_pull ok hp hz, ← Mor.seq_pull,
    tAssoc_nat₃ A.gen C.gen,
    Mor.seq_pull]
  have e := (R.exact_leftG A.gen).sub_pull (C.gen ◁ₐ l.portG p w b) (l.seedJet s w b C Y)
  rw [h.port_pull ok hp hy] at e
  rw [h.toGenericLaws.cyl hp.fits hy ha, e]
  rfl

theorem seed_res (ok : l.slots.GOK w a b) (hy : s.Core C Y) :
    (C.gen ◁ₐ (l.slots.slot w b).map _ (l.slots.res w b a)).push (l.seedJet s w b C Y) =
      l.seedJet s w a C Y := by
  obtain ⟨p,hp⟩ := Tape.Label.SlotOK.exists_port ok.right
  rw [h.seed_push ok.right hp hy, ← Mor.seq_push, ← wl_seq]
  unfold Tape.Label.portG
  rw [Bundle.map_seq_map, h.ambient.portMap_res _ ok hp]
  apply (h.epic ok.left (hp.mono ok.le) C).pull_injective
  rw [h.port_pull ok.left (hp.mono ok.le) hy]
  refine ((C.gen ◁ₐ l.portG p w a).pull_push _).trans ?_
  rw [h.kernel ok.left (hp.mono ok.le)]
  exact (h.lift hp.fits).restrict hy ok.le

theorem seed_rad (ok : l.slots.OK w b) (hy : s.Core C Y)
    {q} (hq : q ∈ t.uses) {u} (hu : w ≤ u) :
    (C.gen ◁ₐ (l.slots.slot w b).map _ (l.slots.rad q w u b)).pull (l.seedJet s u b C Y) =
      l.seedJet s w b C Y := by
  obtain ⟨p,hp⟩ := Tape.Label.SlotOK.exists_port ok
  have e : l.portG p w b ≫ₐ (l.slots.slot w b).map _ (l.slots.rad q w u b) =
      p.radG t q w u ≫ₐ l.portG p u b := by
    unfold Tape.Label.portG Port.radG
    rw [Bundle.map_seq_map, Bundle.map_seq_map, h.ambient.portMap_rad _ ok hp hq hu]
  apply (h.epic ok hp C).pull_injective
  rw [h.port_pull ok hp hy, ← Mor.seq_pull, ← wl_seq, e, wl_seq, Mor.seq_pull,
    h.port_pull (h.valid.mono ok hu) (hp.up hu) hy]
  exact (h.lift hp.fits).rad hy hq hu

theorem seed_dist_le (ok : l.slots.OK w b) (hy : s.Core C Y) (hz : s.Core C Z) :
    dist (l.seedJet s w b C Y) (l.seedJet s w b C Z) ≤ t.mult * b.mass * dist Y Z := by
  obtain ⟨_,hp⟩ := Tape.Label.SlotOK.exists_port ok
  rw [h.seed_push ok hp hy, h.seed_push ok hp hz,
    ← h.toGenericLaws.dist_jet hp.fits hy hz]
  exact Mor.dist_push_le _ _ _

theorem seed_rank (ok : l.slots.OK w b) (hy : s.Core C Y) :
    rk (l.seedJet s w b C Y) = t.mult * b.mass * rk Y := by
  obtain ⟨p,hp⟩ := Tape.Label.SlotOK.exists_port ok
  have e := (len R.G).sb_pull (C.gen ◁ₐ l.portG p w b) (l.seedJet s w b C Y)
  rw [h.port_pull ok hp hy, (h.epic ok hp C).range, inf_top_eq, h.kernel ok hp] at e
  apply add_right_cancel (b := rk (p.D l w b C))
  exact e.symm.trans (((h.lift hp.fits).rank hy).trans (add_comm _ _))

end SlotEstimates
end OAI.NumberTheory.Langlands.FundamentalCurve
