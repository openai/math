module

public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.PreparedSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.A.IntegralEff
import OAI.NumberTheory.Transcendence.MumfordTate.MEff.BeamEff
import OAI.NumberTheory.Transcendence.MumfordTate.MEff.WalkEff
import OAI.NumberTheory.Transcendence.MumfordTate.MEff.GridEff

/-! # Enumerating prepared setups

The probe includes a monodromy assignment on loop classes.
We needn't enumerate or test putative such functions. Instead, use the
actual one determined by the stage and basis.
-/

noncomputable section

open Module Matrix

namespace OAI.NumberTheory.Transcendence.Effective

open MumfordTate.M Betti
open scoped StageEff

variable [StiffGeometry]

private abbrev Index (u f t : ℕ) := Fin u ⊕ Fin f ⊕ Fin t

private abbrev Bases (S : Stage) (u f t : ℕ) :=
  {b : Basis (Index u f t) ℚ (S.hereB ℚ) // S.Based b}

private abbrev Witness (S : Stage) := {v // S.IsBeacon v}

section
variable (S : Stage) [StageRep S] (u f t : ℕ)
  (b : Bases S u f t) (v : Witness S) (P : GL (Fin f) ℚ)

private def candidate : DSetup :=
  @DSetup.mk
    ⟨S, u, f, t,
      ⟨S.monodromy b.val b.property, b.property.coords v.val, P⟩, b.val⟩
    (inferInstance : StageRep S)

private lemma hasMon : (candidate S u f t b v P).obj.P.HasMon :=
  S.monodromy_trans b.val b.property

private lemma prepared (valid : (candidate S u f t b v P).obj.P.Valid) :
    (candidate S u f t b v P).obj.Prepared :=
  ⟨valid, b.property, S.monodromy_matrix b.val b.property, v.val, v.property, rfl⟩

end

private abbrev Result := {d : DSetup // d.obj.Prepared}

private def result (S : Stage) [StageRep S] (u f t : ℕ)
    (b : Bases S u f t) (v : Witness S)
    (p : {P // (candidate S u f t b v P).obj.P.Valid}) : Result :=
  ⟨_, prepared S u f t b v p.val p.property⟩

private abbrev Param := Σ (s : DStage) (u f t : ℕ) (b : Bases s.stage u f t) (v : Witness s.stage),
    {P // (candidate s.stage u f t b v P).obj.P.Valid}

local instance (S : Stage) [StageRep S] : ERep (Witness S) := inferInstance
local instance (S : Stage) [StageRep S] (u f t) : ERep (Bases S u f t) := inferInstance

private def run (p : Param) : Result :=
  result p.1.stage p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2

private lemma surj : Function.Surjective run := by
  rintro ⟨d,h⟩
  obtain ⟨v, hv, hη⟩ := Setup.Prepared.mark h
  have e : candidate d.obj.toStage d.obj.u d.obj.f d.obj.t ⟨_,h.integral⟩ ⟨v,hv⟩ d.obj.P.b = d := by
    unfold candidate
    dsimp only
    rw [hη, ← funext h.mon_eq]
  refine ⟨⟨⟨d.obj.toStage⟩, d.obj.u, d.obj.f, d.obj.t, ⟨_,h.integral⟩,
    ⟨v,hv⟩, d.obj.P.b, ?_⟩, Subtype.ext e⟩
  rw [e]; exact h.valid

variable [AnSA] [CellAPI] [FullMapAPI] [BettiCompute]
  [StageEff] [IntegralEff]

omit [StiffGeometry] in
@[local effect] private lemma bases :
    Can (ESTAGE S, INPUT u f t : ℕ, enumerate (Bases S u f t)) := by
  esa_eff

local macro "CAND " S:ident ppSpace u:ident ppSpace f:ident ppSpace t:ident
    ppSpace b:ident ppSpace v:ident ppSpace P:ident ", " T:term : term =>
  `(ESTAGE $S, INPUT $u:ident $f:ident $t:ident : ℕ,
    INPUT ($b:ident : Bases $S $u $f $t) ($v:ident : Witness $S)
          ($P:ident : GL (Fin $f) ℚ), $T)

@[local effect] private lemma can_candidate :
    Can (CAND S u f t b v P, getE (candidate S u f t b v P)) := by
  eff_intro' S u f t b v P
  eff_change stageData S ∧ₑ getE u ∧ₑ getE f ∧ₑ getE t ∧ₑ
    (getE (S.monodromy b.val b.property) ∧ₑ getE (b.property.coords v.val) ∧ₑ getE P) ∧ₑ
    getE b.val
  esa_eff

variable [ProbeEff]

@[local effect] private lemma valid :
    Can (CAND S u f t b v P, semi (candidate S u f t b v P).obj.P.Valid) := by
  eff_intro' S u f t b v P
  eff_apply ProbeEff.valid _ _ _ _ _ (hasMon S u f t b v P)
  all_goals eff

private lemma enumPrepared : Can (enumerate Result) := by
  eff_enum run
  · exact surj
  · eff
  · unfold run result
    eff

omit [StiffGeometry] in
public theorem PreparedEnum.assemblyStep : PreparedEnum where
  enum := enumPrepared

end OAI.NumberTheory.Transcendence.Effective
