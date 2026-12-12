module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.WeaveExtend
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Piece
public import OAI.NumberTheory.Transcendence.Geo.Deligne.CrossD
public import OAI.NumberTheory.Transcendence.Geo.Deligne.AlgHodge
public import OAI.NumberTheory.Transcendence.Geo.Log.LogPairing

/-!
The de Rham groups as a series (constant as to length), with their
operations, and the map from the extension of Log.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Period

open Arith.Local Weave Geo Deligne
attribute [local irreducible]
  Deligne.extend Deligne.extendMap Deligne.unit
  DiffSpace.derived DiffSpace.derivedF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  DiffSpace.incF
variable (p : ℕ) [Fact p.Prime]

abbrev DSeries : Series (Sch p) := fun _ => dR (Qpbar p)

abbrev dAct : Actions schBC (DSeries p) where
  res _ g := dRbase g.toRingHom
  cup _ := dRcup (Qpbar p)

abbrev LogSeries : Series (Sn p) := fun _ => Log (Qpbar p)

abbrev logAct : Actions snBC (LogSeries p) where
  res _ g := LogBase g.toRingHom
  cup _ := LogCup (Qpbar p)

section

attribute [local semireducible] dR dRbase dRunit dRcup

abbrev NSeries : Series (Sch p) := fun _ => N (Qpbar p)

abbrev nAct : Actions schBC (NSeries p) where
  res _ g := Nbase g.toRingHom
  cup _ := Ncup (Qpbar p)

abbrev fromLog : (LogSeries p).extend.Map (DSeries p) :=
  fun _ => extendMap (LogOpen (Qpbar p))

lemma log_preserves :
    Preserves (logAct p).extend (dAct p) (fromLog p) := by
  have h : Preserves (logAct p) (nAct p).restrict (fun _ => LogOpen (Qpbar p)) :=
    ⟨fun _ g => Cx.NatX.ext fun X =>
      (logsOpen_base DiffSpace.derived g.toRingHom X.unop).symm, fun _ => LogCup_open _⟩
  exact h.extend

lemma log_qiso (h : (LogOpen (Qpbar p)).Qiso) (L : ℕ) :
    (fromLog p L).Qiso :=
  extendMap_qiso h

lemma log_unit (L : ℕ) :
    (restrictMap (fromLog p L)).comp (Deligne.unit (LogSeries p L)) =
      LogToD (Qpbar p) := by
  refine (unit_naturality (LogOpen (Qpbar p))).trans ?_
  exact congrArg (fun m => m.comp (LogOpen (Qpbar p))) (restrict_fullUnit (N (Qpbar p))).symm

end

abbrev liftLog : (LogSeries p).extend.coh.Map (DSeries p).coh :=
  cohMap (fromLog p)

variable {p} {J : Type*} [Category* J] (X : J ⥤ Sn p) (Y : Cell J) (i : ℤ)

/-- De Rham class from log forms on a diagram of pairs. -/
abbrev logD : Piece.H X Y i (Log (Qpbar p)) →+ (Piece.cell Y X).HD i :=
  Piece.record X Y i _ (LogToD (Qpbar p))

lemma liftLog_send (L : ℕ) (x) :
    liftLog p L _ _ (Piece.send Y i X (LogSeries p L) x) = logD X Y i x := by
  rw [Piece.send_record, liftLog, cohMap, Piece.record_post]
  exact congrArg (fun f => Piece.record X Y i _ f x) (log_unit p L)

attribute [local semireducible] dRinc dRF dR
attribute [local implicit_reducible] dRF dR

lemma liftLog_fd {X : Cell (Sch p)} {i : ℤ} {L : ℕ}
    {x} (hx : x ∈ X.FD i L)
    {Q : Series (Sn p)} (f : (LogSeries p).Map Q)
    (hz : (f L).comp (Loginc (Qpbar p) L) = 0) :
    ∃ y, liftLog p L X i y = x ∧
      (X.cohNat (extendMap (f L))).H i y = 0 := by
  obtain ⟨z,rfl⟩ := (X.mem_FD ..).mp hx
  refine ⟨(X.cohNat (extendMap (Loginc (Qpbar p) L))).H i z, ?_, ?_⟩
  · rw [dRinc, extendMap_comp, Cell.cohNat_comp, Cx.Hom.comp_H]
    rfl
  · rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
      ← Cell.cohNat_comp, ← extendMap_comp, hz, extendMap_zero,
      Cell.cohNat_zero, Cx.Hom.zero_H]; rfl

end OAI.NumberTheory.Transcendence.Deep.Period
