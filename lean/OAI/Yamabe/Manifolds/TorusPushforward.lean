module

public import OAI.Yamabe.Manifolds.TorusQuotient
public import Mathlib.Analysis.Fourier.AddCircleMulti

namespace OAI

/-!
Comparison of the ambient `volume` instance on `UnitAddTorus` with the local measure convention
in Mathlib Fourier analysis. In particular the cube integral formula with ambient volume.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace Yamabe.Manifolds

variable {ι : Type*} [Fintype ι]

/-- Product half-open unit cube based at a. -/
def periodBox (a : ι → ℝ) : Set (ι → ℝ) := {x | ∀ i, x i ∈ Ioc (a i) (a i + 1)}

omit [Fintype ι] in
theorem periodBox_eq (a : ι → ℝ) :
    periodBox a = univ.pi (fun i => Ioc (a i) (a i + 1)) := by
  ext; simp [periodBox, Set.mem_pi]

theorem measurableSet_periodBox (a : ι → ℝ) : MeasurableSet (periodBox a) :=
  MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)

omit [Fintype ι] in
theorem injOn_torusQuotient (a : ι → ℝ) : InjOn torusQuotient (periodBox a) := by
  intro x hx y hy h
  ext i
  rw [← AddCircle.equivIoc_coe_of_mem (hx i), ← AddCircle.equivIoc_coe_of_mem (hy i)]
  change ((AddCircle.equivIoc 1 (a i) (torusQuotient x i)).val) = _
  rw [h]
  rfl

omit [Fintype ι] in
theorem image_torusQuotient (a : ι → ℝ) : torusQuotient '' periodBox a = univ := by
  refine eq_univ_of_forall fun x => ?_
  exact ⟨fun i => AddCircle.equivIoc 1 (a i) (x i), fun i => (AddCircle.equivIoc 1 (a i) (x i)).property,
    funext fun _ => AddCircle.coe_equivIoc⟩

theorem measurePreserving_torusQuotient (a : ι → ℝ) :
    MeasurePreserving torusQuotient (volume.restrict (periodBox a)) := by
  rw [periodBox_eq, volume_pi, Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ (fun i => AddCircle.measurePreserving_mk 1 (a i))

theorem volume_unitAddTorus (ι : Type*) [Fintype ι] :
    (volume : Measure (UnitAddTorus ι)) =
      Measure.pi (fun _ => AddCircle.haarAddCircle) := by
  rw [volume_pi]
  simp only [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

theorem integral_torusQuotient {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ι → ℝ) (f : UnitAddTorus ι → V) :
    (∫ x in periodBox a, f (torusQuotient x)) = ∫ y, f y := by
  rw [volume_unitAddTorus]
  exact (UnitAddTorus.integral_preimage f a).symm

end Yamabe.Manifolds

end

end

end OAI
