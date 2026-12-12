module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.LogRecord
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.PPPaid
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPModel

/-!
# Integral certificate to a denominator

The log class entering the record matches an integral universal tray class
at a precision where this is even an equality via an untruncated comparison.
Along a base-change embedding this transfers as a match at the given
precision. Thus one can pay for the record after base change, by comparison
for models.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.IntegralSearch
open Cube
open Deep Deep.Period Arith.Local LogFam

attribute [local irreducible]
  TraySh.U TraySh.U.map CxSh.sectionCx CxSh.god
  CxSh.Arrow.rg CxSh.Hom.rg

attribute [local irreducible] TraySh.trunc

variable {J : Type} [SmallCategory J]

variable {p : ℕ} [Fact p.Prime] {A : Cell J} {i : ℤ}

section Transfer

open LogSch

attribute [local irreducible] Coeffs.Arrow.hcell

variable {M : J ⥤ Families ℤ}
    {F : J ⥤ Families ℚ} {G : J ⥤ Families (Qpbar p)}
    (m : DMap F M (unitsMap gen))
    (u : ℚ →+* Qpbar p) (bc : DMap G F (unitsMap (Sp.map u)))

private lemma overBC :
    OverModel (chart M) (algebraMap ℤ (W p)) (bc.total ≫ m.total) := by
  intro j
  change ((bc.app j).hom.hom ≫ (m.app j).hom.hom) ≫ _ = _
  rw [chart_geom, ← Subsingleton.elim (u.comp (algebraMap ℤ ℚ)) (generify _), Sp.map_comp]
  exact congrArg LogSch.Hom.hom (((m.comp bc).app j).w)

private lemma transfer {L : ℕ∞} {a : Permits F} (b : Permits G)
    {x : (coeffs F).hcell A i} {y : ((chart M).UB L).hcell A i}
    (h : Matches a x ((famU _ m (le_refl L)).hcell A i y)) :
    (overBC m u bc).Agrees b L (bc.coeffArrow.hcell A i x) y := by
  have e : ((famU u bc (le_refl L)).comp (famU _ m le_rfl)).arrow =
      ((overBC m u bc).gen L).arrow := by
    erw [famU, famU, PLRingCoeffs.Chart.comp_UBmap, OverModel.gen]
    exact PLRingCoeffs.Chart.UBmap_arrow_congr (Subsingleton.elim ..)
      ((PLRingCoeffs.Map.comp_arrow ..).trans (plsMap_comp _ _).symm)
  rw [OverModel.Agrees, ← TrayCoeffs.Map.hcell_congr e, TrayCoeffs.Map.hcell_comp_apply]
  exact Matches.transfer a b u bc _ h

end Transfer

variable {pp : PP} [pp.Model] {L : ℕ}

namespace LogRecord

private lemma paid_here {X : J ⥤ SNC (Qpbar p)}
    {M : J ⥤ Families ℤ} (proper : ∀ j, IsProper (M.obj j).π.hom)
    {k : Period.total (logs X) ⟶ Period.total M}
    {hk : OverModel (chart M) (algebraMap ℤ (W p)) k}
    {x : (coeffs (logs X)).hcell A i} {y : ((chart M).UB L).hcell A i}
    (h : hk.Agrees (permits_sn X) L x y) :
    pp.Paid (record X A i x) L := by
  have sq := hk.square_snCenters (fun j => (chart_geom M j).symm ▸ proper j)
  obtain ⟨t,e,_⟩ := PP.Model.sn (pp := pp) sq (sq.overCenter hk) h
  exact ⟨t,e⟩

set_option maxHeartbeats 1200000 in
lemma paid (u : ℚ →+* Qpbar p) {X : J ⥤ SNC ℚ} {a : Permits (logs X)}
    {M : J ⥤ Families ℤ} (proper : ∀ j, IsProper (M.obj j).π.hom)
    (m : DMap (logs X) M (LogSch.unitsMap gen))
    {x : (coeffs (logs X)).hcell A i} {y : ((chart M).UB L).hcell A i}
    (h : Matches a x ((famU _ m le_rfl).hcell A i y)) :
    pp.Paid ((A.mapBase (opn X) (Sp.map u)).pullD i (record X A i x)) L := by
  have ht : pp.Paid (record (extend X u) A i ((bc X u).coeffArrow.hcell A i x)) L :=
    paid_here (pp := pp) proper (transfer m u (bc X u) (permits_sn (extend X u)) h)
  exact (congrArg (fun t => pp.Paid t L) (pull_record X A i u x)).mpr ht

end LogRecord

namespace Frame.Room

variable {F : Frame J} (h : F.Room L)

private lemma match_eval (y : (F.tray L).hcell A i) :
    Matches F.permitsB ((A.cohNat h.evalTray).H i y)
      ((F.genericTray L).hcell A i y) := by
  erw [evalTray, Cell.cohNat_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply]
  exact Matches.full _ h.atB _

set_option maxHeartbeats 1000000 in
lemma paid (u : ℚ →+* Qpbar p) (proj : F.projective)
    (a : ℕ) (y : F.ModelH L a A i) :
    pp.Paid ((A.mapBase F.U (Sp.map u)).pullD i
      (F.record a A i ((A.cohNat (h.evalTrayFil a)).H i y))) L := by
  have sq := h.evalTrayFil_inc a
  rw [F.record_log a proj]
  erw [← AddMonoidHom.comp_apply (g := (A.cohNat (drInc F.lb a)).H i),
    ← Cx.Hom.comp_H, ← Cell.cohNat_comp, ← sq, Cell.cohNat_comp, Cx.Hom.comp_H,
    AddMonoidHom.comp_apply]
  have hp (j) : IsProper (F.lm.obj j).π.hom := by
    change IsProper (F.M.obj j).π
    have := proj.1 j
    exact IsProjective.isProper _
  exact LogRecord.paid u (X := F.pair proj) hp F.generic (match_eval h _)

end Frame.Room

lemma Ticket.isDenom [Accounting] [ArtinKit]
    {X : Cell (SchFT ℚ)} {r a N : ℕ} {x : X.HD i}
    (h : IntegralSearch.Ticket r a (N • x)) :
    pp.IsDenom x r N := by
  obtain ⟨s,large,c⟩ := h
  obtain ⟨y,hy⟩ := Accounting.model s a _ c
  intro q _ u
  apply PP.isDenom_via s.exactTest.2 (s.A.isCart_mapBase s.F.center.U (Sp.map u))
  rw [← hy]
  exact PP.Paid.antitone pp (s.room.atCenter.paid u s.cech.projective a y) large

end OAI.NumberTheory.Transcendence.IntegralSearch
