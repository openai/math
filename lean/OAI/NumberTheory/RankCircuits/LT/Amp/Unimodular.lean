module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Pivot
public import OAI.NumberTheory.RankCircuits.LT.Amp.Group
public import Mathlib.MeasureTheory.Group.ModularCharacter

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2

open MeasureTheory
open scoped NNReal
variable {R : Type*} [CommRing R]

lemma GL.trivial_nnreal [GL.Pivot R]
    (f : GL2 R →* ℝ≥0) (e : ∀ z, f (scalar z) = 1) (g : GL2 R) : f g = 1 := by
  have one (a : ℝ≥0) (h : a*a = 1) : a = 1 := by simpa [← sq] using h
  have t : f turn = 1 := one _ (by
    rw [← map_mul, show (turn : GL2 R) * turn = scalar (-1) by ext <;> simp, e])
  have d (z : Rˣ) : f (diagA z) = 1 := by
    apply one
    have := e z
    rw [← diagA_mul_diagD, diagD_factor] at this
    simpa [t] using this
  refine GL.induct (P := fun g => f g = 1) d (fun x => ?_) t (by intro a b ha hb; rw [map_mul, ha, hb, one_mul]) g
  let h := upper x * diagA (-1)
  have hh : h * h = 1 := by ext <;> simp [h]
  have : f h = 1 := one _ (by rw [← map_mul, hh, map_one])
  simpa [h, d] using this

variable [GL.Pivot R] [TopologicalSpace R] [IsTopologicalRing R]
variable [T2Space R] [LocallyCompactSpace R]

lemma GL.modular_eq_one (g : GL2 R) : Measure.modularCharacterFun g = 1 := by
  refine GL.trivial_nnreal Measure.modularCharacter (fun z => ?_) g
  change Measure.modularCharacterFun _ = _
  rw [Measure.modularCharacterFun_eq_haarScalarFactor Measure.haar]
  refine Eq.trans ?_ (Measure.haarScalarFactor_self (Measure.haar (G := GL2 R)))
  congr 1
  rw [show (fun x => x * scalar z) = (scalar z * ·) from
      funext fun x => (scalar_commute x z).eq.symm,
    map_mul_left_eq_self]

scoped instance glRight [SecondCountableTopology R]
    (μ : Measure (GL2 R)) [μ.IsHaarMeasure] : μ.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    rw [μ.map_right_mul_eq_modularCharacterFun_smul, GL.modular_eq_one, one_smul]

end OAI.NumberTheory.RankCircuits.LT
