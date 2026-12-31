module

public import OAI.NumberTheory.Langlands.Mean.Upper
public import OAI.NumberTheory.Langlands.ERealIntegral
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Extending a probability measure to a mean
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Mean

open _root_.MeasureTheory

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {μ : Mean α}

/-- The mean extends integration of bounded a.e. measurable functions. -/
def Extends (μ : Mean α) (ν : Measure α) : Prop :=
  ∀ f : α → ℝ, HasBound f → AEMeasurable f ν → μ f = ∫ x, f x ∂ν

private lemma int [IsFiniteMeasure ν] {f : α → ℝ} (hb : HasBound f)
    (hm : AEMeasurable f ν) : Integrable f ν := by
  obtain ⟨C,_,h⟩ := hb.exists_pos_norm_le
  exact (integrable_const C).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall h)

lemma Extends.eIntegral_le [IsFiniteMeasure ν] (h : μ.Extends ν) {f : α → EReal}
    (hm : AEMeasurable f ν) : eIntegral ν f ≤ μ.upper f := by
  by_cases he : μ.upper f = ⊤
  · simp [he]
  obtain ⟨b,hb⟩ := μ.upper_ne_top_iff.mp he
  rw [μ.upper_trunc hb]
  refine le_iInf fun a => ?_
  have hm' : AEMeasurable (fun x => (max (f x) ↑a).toReal) ν := by fun_prop
  rw [h _ (hasBound_trunc hb a) hm', ← eIntegral_coe (int (hasBound_trunc hb a) hm')]
  exact eIntegral_mono fun x => (le_max_left ..).trans_eq (coe_trunc hb a x).symm

/-- Extension via Riesz extension on the space of bounded functions. -/
theorem exists_extends (ν : Measure α) [IsProbabilityMeasure ν] : ∃ μ, Extends μ ν := by
  let B : Submodule ℝ (α → ℝ) :=
    { carrier := {f | HasBound f}
      zero_mem' := HasBound.const (α := α) (0 : ℝ)
      add_mem' := fun {f g} => HasBound.add (f := f) (g := g)
      smul_mem' := fun c f h => HasBound.const_mul (f := f) h c }
  let A : Submodule ℝ B :=
    { carrier := {f | Integrable f.val ν}
      zero_mem' := integrable_const (0:ℝ)
      add_mem' := fun {f g} => Integrable.add (f := f.val) (g := g.val)
      smul_mem' := fun c f h => Integrable.const_mul (f := f.val) h c }
  let L : B →ₗ.[ℝ] ℝ :=
    ⟨A, { toFun := fun f => ∫ x, f.val.val x ∂ν
          map_add' := fun f g => integral_add (f := f.val.val) (g := g.val.val) f.prop g.prop
          map_smul' := fun c f => integral_const_mul c f.val.val }⟩
  let cone : PointedCone ℝ B :=
    { carrier := {f | ∀ x, 0 ≤ f.val x}
      zero_mem' := fun _ => le_rfl
      add_mem' := fun hf hg x => add_nonneg (hf x) (hg x)
      smul_mem' := fun c f hf x => mul_nonneg c.prop (hf x) }
  obtain ⟨m,he,hm⟩ := riesz_extension cone L
    (fun f hf => integral_nonneg (f := f.val.val) hf)
    (fun y => by
      obtain ⟨c,hc⟩ := (show HasBound y.val from y.prop).lower
      refine ⟨⟨⟨_, HasBound.const (-c)⟩, integrable_const (-c)⟩, fun x => ?_⟩
      change 0 ≤ -c + y.val x
      linarith [hc x])
  obtain ⟨n,hn⟩ := m.exists_extend
  have hi (f : α → ℝ) (hb : HasBound f) (hf : Integrable f ν) : n f = ∫ x, f x ∂ν :=
    (DFunLike.congr_fun hn ⟨f,hb⟩).trans (he ⟨⟨f,hb⟩,hf⟩)
  refine ⟨⟨n, ?_, ?_⟩, fun f hb hf => hi f hb (int hb hf)⟩
  · intro c
    exact (hi _ (.const c) (integrable_const c)).trans (by simp)
  · intro f g hf hg h
    change n f ≤ n g
    rw [← sub_nonneg, ← map_sub]
    exact (hm ⟨g-f,hg.sub hf⟩ (fun x => sub_nonneg.mpr (h x))).trans_eq
      (DFunLike.congr_fun hn ⟨g-f,hg.sub hf⟩).symm

end OAI.NumberTheory.Langlands.Mean
