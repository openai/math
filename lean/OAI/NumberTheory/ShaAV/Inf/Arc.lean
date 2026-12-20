module

public import OAI.NumberTheory.ShaAV.Inf.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Formal points over power series rings
-/

@[expose] public section
noncomputable section

namespace SAV

instance {σ : Type*} : Aug (MvPowerSeries σ ℂ) where
  res :=
    { MvPowerSeries.constantCoeff with
      commutes' := by simp [MvPowerSeries.algebraMap_apply] }
  unit := fun h =>
    MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

lemma Aug.res_series {σ : Type*} (f : MvPowerSeries σ ℂ) :
    Aug.res f = f.constantCoeff := rfl

/-- By an arc with parameters `σ` we mean a formal point over `ℂ⟦σ⟧`. -/
abbrev PV.Arc (X : PV) (σ : Type*) := X.Inf (MvPowerSeries σ ℂ)

@[simp] lemma PV.Inf.constantCoeff_coord {X : PV} {σ : Type*} (p : X.Arc σ) (i : X.ι) :
    (p.coord i).constantCoeff = X.coord p.base i := p.reduce i

end SAV
