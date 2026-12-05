module

public import OAI.Yamabe.Manifolds.Density.Frame
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace OAI

/-! Unit-volume linear frames for integration on vector spaces. -/

@[expose] public section
noncomputable section

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace Yamabe.Manifolds

namespace Density

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n m : ℕ}
  [MeasurableSpace E] [MeasurableSpace F]

structure UnitFrame (μ : Measure E) (e : (Fin n → ℝ) →L[ℝ] E) : Prop where
  bijective : Bijective e
  measurePreserving : MeasurePreserving e volume μ

lemma splitAppend_preserving (n m : ℕ) : MeasurePreserving (splitAppend n m) := by
  have h : MeasurePreserving (fun x : Fin (n+m) → ℝ =>
      (x ∘ finSumFinEquiv : Fin n ⊕ Fin m → ℝ)) :=
    measurePreserving_arrowCongr' _ _ finSumFinEquiv.symm (.refl ℝ)
      (fun _ => MeasurePreserving.id _)
  exact (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => ℝ)).comp h

namespace UnitFrame

variable {μ : Measure E} {ν : Measure F} {e : (Fin n → ℝ) →L[ℝ] E} {f : (Fin m → ℝ) →L[ℝ] F}

lemma finrank (h : UnitFrame μ e) : Module.finrank ℝ E = n := by
  rw [←(frameEquiv e h.bijective).toLinearEquiv.finrank_eq, Module.finrank_fin_fun]

lemma finiteDimensional (h : UnitFrame μ e) : FiniteDimensional ℝ E :=
  .of_surjective e.toLinearMap h.bijective.surjective

lemma id (n : ℕ) : UnitFrame volume (ContinuousLinearMap.id ℝ (Fin n → ℝ)) :=
  ⟨bijective_id, .id _⟩

lemma real : UnitFrame volume realFrame :=
  ⟨realFrame_bijective, measurePreserving_funUnique _ _⟩

lemma cast (he : UnitFrame μ e) (h : n = m) : UnitFrame μ (castFrame h e) := by cases h; exact he

lemma append (he : UnitFrame μ e) (hf : UnitFrame ν f) :
    UnitFrame (μ.prod ν) (Density.append e f) :=
  ⟨append_bijective _ _ he.bijective hf.bijective,
    (he.measurePreserving.prod hf.measurePreserving).comp (splitAppend_preserving n m)⟩

lemma cons (he : UnitFrame μ e) : UnitFrame (volume.prod μ) (Density.cons e) := by
  rw [cons_eq_append]; exact (real.append he).cast _

end UnitFrame

lemma splitCons_preserving (n : ℕ) : MeasurePreserving (splitCons n) :=
  (UnitFrame.id n).cons.measurePreserving

lemma UnitFrame.frameBasis_addHaar [BorelSpace E]
    (e : (Fin n → ℝ) →L[ℝ] E) (he : Bijective e) :
    UnitFrame (frameBasis e he).addHaar e := by
  let : FiniteDimensional ℝ E := .of_surjective e.toLinearMap he.surjective
  refine ⟨he, e.continuous.measurable, ?_⟩
  have hv : (Pi.basisFun ℝ (Fin n)).addHaar = volume := by
    rw [Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun,
      addHaarMeasure_eq_volume_pi]
  rw [←hv]
  exact Module.Basis.map_addHaar _ (frameEquiv e he)

lemma UnitFrame.addHaar [BorelSpace E] (b : Module.Basis (Fin n) ℝ E) :
    UnitFrame b.addHaar (ofCol b) := by
  have hb : frameBasis (ofCol b) (ofCol_basis_bijective b) = b :=
    DFunLike.coe_injective ((frameBasis_coe _ _).trans (col_ofCol _))
  simpa only [hb] using frameBasis_addHaar (ofCol b) (ofCol_basis_bijective b)

end Density

end Yamabe.Manifolds

end

end

end OAI
