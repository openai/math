module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Basic
public import OAI.NumberTheory.Transcendence.Geo.Log.Assoc
import OAI.NumberTheory.Transcendence.Geo.Log.Ordinary

/-!
# Strict maps of PD trays

Extension of log structures along frame maps.
Elimination across a strict map.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tray

open Function

universe u

section extend

variable (T : Tray.{u}) {R : Frame.{u}} (φ : T.toFrame.Hom R)

@[expose] public section

abbrev extendedLog : Prelog R.deg0 :=
  (T.log.push φ.f0).assoc

def extendLogHom : T.log.Hom (T.extendedLog φ) φ.f0 :=
  (T.log.push φ.f0).toAssoc.comp (T.log.pushHom φ.f0)

lemma extendLogHom_strict : (T.extendLogHom φ).IsStrict :=
  (T.log.push φ.f0).toAssoc_strict.comp (T.log.pushHom_strict _)

lemma extendedLog_isLog : (T.extendedLog φ).IsLog := Prelog.assoc_isLog _

end

private lemma logPart_ex :
    ∃ l : (T.extendedLog φ).M → R,
      Diff.LogPart _ (RingHom.id _) (fun x : R.deg0 => R.d x) l ∧
      ∀ m, l ((T.extendLogHom φ).map m) = φ.f (T.dlog m) := by
  have h : (Diff.abs (T.extendedLog φ)).IsOrd (RingHom.id _) (fun x => R.d x) :=
    { add := by simp
      mul := R.d_mul_deg0
      const := False.elim
      chain := False.elim }
  refine h.exists_logPart (T.extendLogHom_strict φ) ⟨by simp, fun m => ?_⟩
  change R.d (φ.f (T.log.α m)) = φ.f0 _ • _
  rw [← φ.map_d, T.d_α, φ.map_smul]

public def extendedDLog : (T.extendedLog φ).M → R := (logPart_ex T φ).choose

private lemma logPart :
    Diff.LogPart _ (RingHom.id _) (fun x : R.deg0 => R.d x) (T.extendedDLog φ) :=
  (logPart_ex T φ).choose_spec.1

private lemma extendedDLog_unit (u : R.deg0ˣ) :
    T.extendedDLog φ ((T.extendedLog_isLog φ).unit u) = R.dlogUnit u := by
  apply R.eq_dlogUnit
  simpa using ((logPart T φ).α ((T.extendedLog_isLog φ).unit u)).symm

public lemma extendedDLog_map (m) :
    T.extendedDLog φ ((T.extendLogHom φ).map m) = φ.f (T.dlog m) :=
  (logPart_ex T φ).choose_spec.2 m

@[expose] public section

/-- Extend the log structure of `T` to `R`. -/
abbrev extendLog (h : R.UnitOK) : Tray where
  toFrame := R
  unitOK := h
  log := T.extendedLog φ
  isLog := T.extendedLog_isLog φ
  cancel := inferInstance
  dlog := T.extendedDLog φ
  dlog_mul := by exact (logPart T φ).mul
  d_α := by exact (logPart T φ).α
  dlog_mem n := by
    obtain ⟨m, u, rfl⟩ := (T.extendLogHom_strict φ).surj (T.extendedLog_isLog φ) n
    rw [(logPart T φ).mul, extendedDLog_unit, extendedDLog_map]
    exact add_mem (φ.map_mem (T.dlog_mem _)) (R.dlogUnit_mem _)
  d_dlog n := by
    obtain ⟨m, u, rfl⟩ := (T.extendLogHom_strict φ).surj (T.extendedLog_isLog φ) n
    rw [(logPart T φ).mul, extendedDLog_unit, extendedDLog_map, map_add, ← φ.map_d]
    simp

variable (h : R.UnitOK)

def toExtend : T.Hom (T.extendLog φ h) where
  toFrame := φ
  log := T.extendLogHom φ
  map_dlog _ := (extendedDLog_map ..).symm

@[simp] lemma toExtend_toFrame : (T.toExtend φ h).toFrame = φ := rfl

lemma toExtend_strict : (T.toExtend φ h).log.IsStrict := T.extendLogHom_strict φ

end
end extend

@[expose] public section

namespace Hom

variable {T S A : Tray} {φ : T.Hom S} (h : φ.log.IsStrict)
include h

lemma strict_ext {ψ τ : S.Hom A} (e : ψ.toFrame = τ.toFrame)
    (k : ψ.comp φ = τ.comp φ) : ψ = τ := by
  obtain ⟨_, _, _⟩ := ψ
  obtain ⟨_, _, _⟩ := τ
  cases e
  exact ext' rfl (congrArg Prelog.Hom.map (h.ext A.isLog (congr_map k)))

section

variable (τ : T.Hom A) (g : Frame.Hom S A) (e : g.comp φ.toFrame = τ.toFrame)

/-- Descent across a strict map. -/
def desc : S.Hom A where
  toFrame := g
  log := h.desc A.isLog g.f0 (τ.log.ofEq (congrArg (·.f0) e.symm))
  map_dlog n := by
    obtain ⟨m, u, rfl⟩ := h.surj S.isLog n
    rw [S.dlog_mul, map_add, S.dlog_unit, map_mul, A.dlog_mul,
      Prelog.Hom.map_unit _ _ A.isLog, A.dlog_unit, h.desc_apply,
      ← φ.map_dlog, g.map_dlogUnit]
    rw [show g.f (φ.f (T.dlog m)) = τ.f (T.dlog m) from Frame.Hom.congr_f e _,
      τ.map_dlog]
    rfl

@[simp] lemma desc_toFrame : (desc h τ g e).toFrame = g := rfl

@[simp] lemma desc_comp : (desc h τ g e).comp φ = τ :=
  ext' e (MonoidHom.ext (h.desc_apply _ _ _))

@[simp] lemma desc_map (m) : (desc h τ g e).map (φ.map m) = τ.map m :=
  congr_map (desc_comp h τ g e) m

end

end Hom
end
end OAI.NumberTheory.Transcendence.Tray
