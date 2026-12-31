module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Factors
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Theory
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Cog
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Pitch
import OAI.NumberTheory.Langlands.Fr.Valuation
import OAI.NumberTheory.Langlands.Fr.Height

/-! # Calibration -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate

open Digit Period Fr Matrix Real

attribute [local instance] degreeAPI

variable {p : Nat.Primes}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {a : S.QuakeShape} {s : Bool}
  [HaveRep] {X : l.Plate a s}

lemma sane (hx : X.Realized) {d} (hd : Cursor.Ready (a.arr s) p d) (b j) :
    (X.path d b j).Sane := by
  refine ⟨?_,?_⟩
  · exact step_path ..
  rw [Traj.mean, scan_height hx hd]
  · exact add_eq_zero_iff_neg_eq.mpr (X.offVol d b).symm
  · rw [deg_rat,X.det_mainRat,Padic.valuation_one]

omit [HaveRep] in
private lemma ld_uniform (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℤ) :
    ld (uniform p ι ^ m) = -(m * (Fintype.card ι * log p)) := by
  rw [ld, uniform, map_zpow, GeneralLinearGroup.det_scalar, Units.val_zpow_eq_zpow_val,
    Units.val_pow_eq_pow_val]
  change log ‖((p.val : ℚ_[p.val]) ^ _) ^ _‖ = _
  rw [norm_zpow,norm_pow,Padic.norm_p,log_zpow,log_pow,log_inv]
  ring

lemma period_vol (X : l.Plate a s) (d b m) :
    (X.period d b m).ml.vol =
      ((p.val : ℝ) ^ m * Real.exp (-(b.elim d.mainR d.auxR))) ^ Fintype.card (S.Idx b) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
  refine log_injOn_pos (Compression.IsML.vol_pos _) (by rw [Set.mem_Ioi]; positivity) ?_
  rw [log_vol,period,logVol_atP,← Period.offVol,X.offVol,rung,ld_mul,
    ld_uniform,ld_ref,log_pow,log_mul (zpow_pos hp _).ne' (exp_ne_zero _),log_zpow,log_exp]
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate
