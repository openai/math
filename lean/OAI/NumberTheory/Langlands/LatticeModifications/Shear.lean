module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.RepPrisms

/-! Static shear and archimedean scalar. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Matrix _root_.NumberField
local notation "mg" => GeneralLinearGroup.map

namespace Rep

open Analysis.Langlands Langlands

variable (ι : Type) [Fintype ι] [DecidableEq ι]
  {R R' : Type} [CommRing R] [CommRing R']

lemma real_oo (r : ℝ) :
    mg Adele.real (oo ι r) =
      GeneralLinearGroup.scalar ι (Units.mk0 _ (Real.exp_ne_zero r)) := by
  rw [oo, GeneralLinearGroup.map_scalar]
  refine congrArg _ (Units.ext ?_)
  let v : InfinitePlace ℚ := default
  apply (v.toPlace.standardRat ℝ).symm.injective
  refine ((v.toPlace.standardRat ℝ).symm_apply_apply _).trans ?_
  exact (congrArg Units.val (Idele.archScalar_infinite ..)).trans (by
    rw [Idele.scalarAt_val, coe_logEquiv_symm_apply]; rfl)

lemma padic_oo (p : ℕ) [Fact p.Prime] (r : ℝ) :
    mg (Adele.padic p) (oo ι r) = 1 := by
  rw [oo, GeneralLinearGroup.map_scalar]
  refine Eq.trans (congrArg _ (Units.ext ?_)) (map_one _)
  apply (algebraMap _ (FinPlace.rat p).toPlace.Comp).injective
  change algebraMap _ _ (Adele.padic _ _) = algebraMap _ _ 1
  rw [Adele.algebraMap_padic, map_one]
  exact congrArg Units.val (Idele.archScalar_finite ..)

lemma det_shearBy (x : R) : (shearBy ι x).val.det = 1 := by
  rw [shearBy, det_blocksR]
  exact Finset.prod_eq_one fun _ _ => det_transvection_of_ne _ _ (by decide) _

lemma inv_shearBy (x : R) : (shearBy ι x)⁻¹ = shearBy ι (-x) := by
  rw [shearBy, ← map_inv, shearBy]
  exact congrArg _ (funext fun _ => Units.ext rfl)

lemma shearBy_zero : shearBy ι (0 : R) = 1 := by
  rw [shearBy]
  exact Eq.trans (congrArg _ (funext fun _ => Units.ext (transvection_zero ..))) (map_one _)

lemma shearBy_apply (x : R) (i j) :
    (shearBy ι x).val i j =
      if i = j then 1 else
      if i.1 = .std ∧ j.1 = .triv ∧ i.2 = j.2 then x else 0 := by
  rcases i with ⟨a,u⟩
  rcases j with ⟨b,v⟩
  simp only [shearBy, blocksR_apply, transvection, Matrix.add_apply, one_apply, single, of_apply,
    Prod.mk.injEq]
  by_cases h : u = v
  · simp only [h, ↓reduceIte, and_true]
    cases a <;> cases b <;> simp
  · simp [h]

lemma map_shearBy (f : R →+* R') (x : R) :
    mg f (shearBy ι x) = shearBy ι (f x) := by
  ext i j
  simp [shearBy_apply, apply_ite f]

end Rep

namespace FieldSetup

open Rep

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F) (p : Nat.Primes)

lemma det_shear (h : S.tilt = none) : S.shear.val.det = 1 := by
  rw [shear, h]
  exact det_shearBy ..

lemma real_shear : mg Adele.real S.shear = 1 := by
  have : Adele.real finiteOne = 0 := (Place.standardRat _ ℝ).map_zero
  unfold shear
  cases S.tilt with
  | some B => exact B.arch
  | none => dsimp; rw [map_shearBy, map_mul, this, zero_mul, shearBy_zero]

@[expose] noncomputable def staticShear : GL S.Main ℚ_[p.val] :=
  shearBy _ (S.conductor : ℚ_[p.val])⁻¹

lemma shearP_eq (h : S.tilt = none) : S.shearP p = shearBy _ (S.conductor : ℚ_[p.val])⁻¹ := by
  have : Adele.padic p.val finiteOne = 1 := (Place.standardRat _ _).map_one
  rw [shearP, shear, h]
  dsimp
  rw [map_shearBy, map_mul, this, one_mul]
  simp

lemma whole_staticShear (h : ¬p.val ∣ S.conductor) :
    Whole (S.staticShear p) ∧ Whole (S.staticShear p)⁻¹ := by
  have hn : ‖(S.conductor : ℚ_[p.val])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (p.property.coprime_iff_not_dvd.mpr h)
  rw [staticShear, inv_shearBy]
  constructor <;> intro i j <;> rw [shearBy_apply] <;> split_ifs <;> simp [hn]

lemma whole_shearP (h : ¬p.val ∣ S.conductor) :
    Whole (S.shearP p) ∧ Whole (S.shearP p)⁻¹ := by
  cases e : S.tilt with
  | some B =>
    rw [shearP, shear, e]
    exact B.good p h
  | none =>
    rw [S.shearP_eq p e]
    exact S.whole_staticShear p h

end FieldSetup
end OAI.NumberTheory.Langlands.LatticeModifications
