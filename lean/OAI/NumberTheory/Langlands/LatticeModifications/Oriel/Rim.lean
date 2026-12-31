module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Hood
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.WatchPacket
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Exhibit.ExhibitService
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw

import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Flow

/-! # Carrying records from stereoscopic wheels -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


variable [CastLaw] [Service] [MonocleAPI] [OpenWater] [CanvasLaw] [HoodAPI]

section

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records} {b s}
  (hb : t.Backed U F a m b s)
  {c z : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}

include hb

variable {w : (x.scene U F m).seed.Obj} {y : ℚ} {B : (x.venue U c F m).C.Obj}
  {f : B ⟶ ((x.scene U F m).gen c).obj w}

theorem readRim [IrisAPI] [PackLaw]
    (hf : Wh t U F a m c z w y f)
    {r : ℝ} (g : Y.Good r)
    (S : (bare x U F m).studio.Sightline F.cone c Y)
    {p : (bare x U F m).test.Packet} (one : (bare x U F m).test.rank p = 1) :
    RecordsAt t U F a m c w y f Y S p := by
  have h := HoodAPI.hood hb
  obtain ⟨_,_,_,k,reach,-⟩ := h.wheel
  exact (watch_packet k reach (MonocleAPI.get hb).some h.groove hb hf g S one).records

lemma bureauRim [HarborCore] [WhAPI] [DayLaw] : Bureau x U b s c F m w := by
  obtain ⟨_,_,_,k,-,high⟩ := (HoodAPI.hood hb).wheel
  have pr := hb.choose_spec.age.polished.toProduction
  have g := (bare x U F m).studio.heart.master.toGood
  let dsp := flowing c w k.cal.pencil pr high g (pr.valid.sightline c g).some
  exact Exhibit.bureau (dsp.has_slot hb) (dsp.vivid _ _ pr k.covers)

end

theorem bureauProof [HarborCore] [WhAPI] [DayLaw] : BureauAPI where
  bureau x U b s c F m w :=
    let fromCarve {P X f} (h : Carve U b s c F m w P (B := X) f) :
        Bureau x U b s c F m w :=
      let ⟨_,_,_,_,hb,_⟩ := h; bureauRim hb
    { leads := fun h => (fromCarve h).leads h
      same := fun h => (fromCarve h).same h
      top := fun h => (fromCarve h).top h
      dock := fun h => (fromCarve h).dock h }

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
