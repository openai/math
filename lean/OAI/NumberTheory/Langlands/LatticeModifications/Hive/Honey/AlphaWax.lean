module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.AlphaComb
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Height
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Whole

/-!
# Period constraints
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey

open Matrix Period FieldSetup Rep
local notation "mg" => GeneralLinearGroup.map

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F) (p : Nat.Primes)

def cask (z : Fˣ) : GL S.Main (Adele ℚ) :=
  S.shear⁻¹ * shadow S (Adele ℚ) z * S.shear

lemma cask_smul (y z : Fˣ) (t : ℚ) (h : z.val = t • y.val) :
    (cask S z).val = algebraMap ℚ (Adele ℚ) t • (cask S y).val := by
  unfold cask
  simp only [Units.val_mul, shadow_smul S _ y z t h, mul_smul_comm, smul_mul_assoc]

def Cured (z : Fˣ) : Prop :=
  ∀ q : Nat.Primes, q.val ≠ p → Whole (mg (Adele.padic q.val) (cask S z))

def footing (a : S.QuakeShape) (d : S.Dial) : GL S.Main ℝ :=
  mg Adele.real (S.absAdele 1 (d.bias a.step) d.mainScale)

variable {S p} {l : S.Scope p} {a : S.QuakeShape} {s : Bool}
  (X : l.Plate a s) (z : Fˣ)

lemma wax_donor (h : Whole (castQ ℚ_[p.val] (comb S z))) (n : ℤ) :
    lat (castQ ℚ_[p.val] (comb S z) * X.rung none n) ≤ lat (X.rung none n) := by
  have e : Commute (castQ _ (comb S z)) (X.rung none n) :=
    ((uniform_commute ..).symm.zpow_right n).mul_right (comb_Wp_comm S p z X.h)
  rw [e.eq, lat_le_iff_whole, inv_mul_cancel_left]
  exact h

lemma wax_away (h : Cured S p z) (d e : S.Dial) (q : Nat.Primes) (hq : q.val ≠ p) :
    lat (castQ _ (comb S z) * (X.mainΛ d).fin q) ≤ lat ((X.mainΛ e).fin q) := by
  have eq (d) : (X.mainΛ d).fin q = S.Wp q X.h * S.shearP q :=
    S.absWp q S.isW_solved ..
  rw [eq, eq, lat_le_iff_whole, (comb_Wp_comm S q z X.h).left_comm, _root_.mul_inv_rev,
    mul_assoc, inv_mul_cancel_left, ← mul_assoc]
  specialize h q hq
  rw [cask, map_mul, map_mul, map_inv, map_shadow] at h
  exact h

open MGL

-- The part depending on the plate commutes with our mixer and cancels;
-- factorization as in FieldSetup.Flow.
lemma wax_arch (d e : S.Dial) :
    (X.mainΛ d).trans (X.mainΛ e) (comb S z) =
      (footing S a e)⁻¹ * castQ ℝ (comb S z) * footing S a d := by
  let c := -(logDet X.h).toAdd + Digit.logP p * X.degree
  let g := MGL.split _ _ (.ofAdd c) * X.h
  have fac (d) :
      (X.mainΛ d).real = (footing S a d)⁻¹ * (mg Adele.real (S.W g))⁻¹ := by
    rw [footing, ← _root_.mul_inv_rev, ← map_mul]
    have eq : MGL.split _ _ (.ofAdd (X.adjust d)) * X.h =
        g * MGL.split _ _ (.ofAdd (d.bias a.step)) := by
      change MGL.split _ _ (.ofAdd c * _) * _ = _
      erw [map_mul, mul_assoc, (split_commute _ X.h).eq, ← mul_assoc]
      rfl
    change (mg Adele.real (S.absAdele X.h (X.adjust d) _))⁻¹ = _
    have e : Commute (Rep.oo _ d.mainScale) (S.W g) :=
      GeneralLinearGroup.scalar_commute ..
    rw [absAdele, absAdele, eq, map_mul S.W, mul_one, e.left_comm, mul_assoc]
  have H := (comb_W_comm S z g).map (mg Adele.real)
  rw [map_shadow] at H
  change Commute (castQ ℝ (comb S z)) _ at H
  rw [Period.trans, fac, fac, _root_.mul_inv_rev, inv_inv, inv_inv]
  simp only [mul_assoc]
  rw [H.left_comm, inv_mul_cancel_left]

end OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey
