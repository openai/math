module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bong.Peak
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bong.Toll
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSpine
import OAI.NumberTheory.Langlands.EulerBridge
import OAI.NumberTheory.Langlands.LocOps
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.Param.TimeTrivialBasic
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.URep.Class.GlobalLanglandsGroupTimeMult

/-! # Compact moments -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

open PNT _root_.Filter

open GlobalLanglandsGroup

lemma pulse [_root_.OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra] [LocSpine] [EulerPNT] {B : Base} [B.Valid]
    (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F) :
    Moments (ideals F) (fun v => (gFrob T.K e v).2) := by
  intro Q
  let p : ZF T.K e →ₜ* KF T.K e := .snd ..
  have hp : DenseRange p := (show Function.Surjective p from fun x => ⟨(1,x),rfl⟩).denseRange
  let R := Q.comp p
  obtain ⟨E, hE⟩ := R.unitary_iff_exists.mp (Q.unitary_of_compact.comp p)
  have ht : Toll R.locFamily.euler E.timeMult := by
    rw [← R.fullEuler_eq_locFamily, ← hE]; exact toll T E
  have ht' : E.toParam.TimeTrivial := hE.symm ▸ Q.timeTrivial_comp_snd
  have hl := ht.sharp (fun _ =>
    E.timeMult_eq_zero_of_const E.rep_toParam.symm ht'.rep_one)
  rw [E.timeMult_at_zero, ← URep.Class.homDim_toParam, URep.Class.toParam_one, hE] at hl
  have he : (1 : Param _).homDim R = (1 : Param _).homDim Q := by
    simpa [R] using Param.homDim_comp_of_denseRange 1 Q p hp
  rw [he] at hl
  apply hl.std.congr_cofinite
  filter_upwards [LocSM1.unram R] with v hv
  change R.char (gFrob T.K e v) = (R.locFin v).eulerRoots.sum
  rw [hv.eulerRoots_frob, ← R.gFrobRoots_eq, R.sum_gFrobRoots]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

