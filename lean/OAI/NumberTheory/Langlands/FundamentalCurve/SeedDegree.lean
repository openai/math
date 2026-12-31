module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotEstimates
import OAI.NumberTheory.Langlands.PortGlue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Degree of a seed jet
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet
open scoped Ac


variable {R : Arith}

/-- The generic fiber of the left whiskering. -/
theorem fiberLeft (C A B : R.Bundle) (f : Mor A.obj B.obj) :
    (C.tensor A).map (C.tensor B) (C.obj ◁ₐ f) = C.gen ◁ₐ A.map B f := by
  rw [Bundle.map_tensor, Bundle.map_aid]

variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (l : t.Label G) (s : Sample P G)

namespace SlotEstimates
variable {l s}
variable (h : SlotEstimates l s)
variable {p : Port L} {w : ℝ} {a b : Profile G} {C : R.Bundle} {Y Z : C.Cut}
include h

theorem extend (ok : l.slots.OK w b) (hp : p.Broad w b) (hy : s.Code C Y) :
    ThickLaws' l s p w b C Y :=
  h.extended (h.covers _) hp (Tape.Label.SlotOK.toFirm ok) hy

theorem seed_rat (ok : l.slots.OK w b) (hy : s.Code C Y) :
    (C.tensor (l.slots.slot w b)).Rational (l.seedJet s w b C Y) := by
  obtain ⟨p,hp⟩ := Tape.Label.SlotOK.exists_port ok
  have e := (h.extend ok hp hy).rational.push (C.tensor (l.slots.slot w b))
    (C.obj ◁ₐ l.portMap p w b)
  rw [fiberLeft] at e
  rw [h.seed_push ok hp hy.core]
  exact e


local notation "sato" P:arg f:arg =>
  Bundle.sat (C.tensor (Port.S P t w)) (jet l s P w f C Y)
local notation "seedSat" f:arg =>
  Bundle.sat (C.tensor (l.slots.slot w f)) (l.seedJet s w f C Y)
local notation "ar" P:arg f:arg => (C.obj ◁ₐ l.portMap P w f)

theorem epic_sat (ok : l.slots.OK w b) (hp : p.Broad w b) :
    (ar p b).Epic :=
  (R.rightExact_left _).map_epic (h.ambient.portMap_epic _ ok hp)

theorem port_sat (ok : l.slots.OK w b) (hp : p.Broad w b) (hy : s.Code C Y) :
    (ar p b).pull (seedSat b) = sato p b := by
  rw [← (h.seed_rat ok hy).sat_pull (C.tensor (p.S t w)), fiberLeft]
  erw [h.port_pull ok hp hy.core]

theorem den_eq (ok : l.slots.OK w b) (hp : p.Broad w b) :
    p.D l w b C =
      ((C.tensor (p.S t w)).map (C.tensor (l.slots.slot w b)) (ar p b)).ker := by
  rw [fiberLeft]
  exact (h.kernel ok hp C).symm

theorem kernel_sat (ok : l.slots.OK w b) (hp : p.Broad w b) :
    (C.tensor (p.S t w)).sat (p.D l w b C) = (ar p b).ker := by
  rw [h.den_eq ok hp, Bundle.sat_ker]

theorem seed_sat (ok : l.slots.OK w b) (hp : p.Broad w b) (hy : s.Code C Y) :
    (ar p b).push (sato p b) = seedSat b := by
  rw [← h.port_sat ok hp hy, (h.epic_sat ok hp).push_pull]


theorem seed_res_sat (ok : l.slots.GOK w a b) (hy : s.Code C Y) :
    (C.obj ◁ₐ l.slots.res w b a).push (seedSat b) = seedSat a := by
  obtain ⟨p,hp⟩ := Tape.Label.SlotOK.exists_port ok.right
  have hq := hp.mono ok.le
  rw [← h.seed_sat ok.right hp hy, ← Mor.seq_push, ← wl_seq,
    h.ambient.portMap_res _ ok hp]
  apply (h.epic_sat ok.left hq).pull_injective
  rw [Mor.pull_push, ← h.kernel_sat ok.left hq, h.port_sat ok.left hq hy]
  exact (h.extend ok.right hp hy).restrict ok.le le_rfl
    (h.rational ok.left hq) (h.rational ok.right hp)

theorem seed_d (ok : l.slots.OK w b) (hy : s.Code C Y) :
    ((C.tensor (l.slots.slot w b)).d (l.seedJet s w b C Y)).toReal =
      rk Y * (l.slots.slot w b).deg + t.mult * b.moment * (C.d Y).toReal := by
  obtain ⟨p,hp⟩ := Tape.Label.SlotOK.exists_port ok
  have q : QProj (l.portMap p w b) ((p.S t w).sat (p.F l w b)) :=
    ⟨h.ambient.portMap_epic _ ok hp,h.ambient.portMap_ker _ ok hp⟩
  have den : (C.tensor (p.S t w)).Rational (p.D l w b C) := by
    rw [h.den_eq ok hp]
    exact ⟨_,Bundle.fiber_ker ..⟩

  have k := h.extend ok hp hy
  rw [(h.seed_rat ok hy).d_eq, (q.size (h.rational ok hp)).2, ← k.degree,
    k.rational.d_eq, den.d_eq, ← h.port_sat ok hp hy,
    h.kernel_sat ok hp, R.deg_pull_of_epic (h.epic_sat ok hp)]
  simp only [EReal.toReal_coe]
  ring

end SlotEstimates
end OAI.NumberTheory.Langlands.FundamentalCurve
