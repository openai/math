module

public import OAI.NumberTheory.RankCircuits.Window.Heat.Gauss

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


abbrev RailPoint := ℝ × ℝ × ℝ

def rot (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (cos θ * v.1 + sin θ * v.2, -sin θ * v.1 + cos θ * v.2)

@[fun_prop] lemma continuous_rot : Continuous (Function.uncurry rot) := by
  unfold Function.uncurry rot; fun_prop

@[fun_prop] lemma measurable_rot : Measurable (Function.uncurry rot) :=
  continuous_rot.measurable

lemma rot_rot (θ φ : ℝ) (v : ℝ × ℝ) : rot θ (rot φ v) = rot (θ + φ) v := by
  simp only [rot, cos_add, sin_add]
  congr 1 <;> ring

lemma rot_zero (v : ℝ × ℝ) : rot 0 v = v := by simp [rot]

def railShift (d θ : ℝ) (z : RailPoint) : RailPoint :=
  (z.1 + d, rot θ z.2)

@[fun_prop] lemma continuous_railShift (d θ : ℝ) : Continuous (railShift d θ) := by
  unfold railShift; fun_prop

@[fun_prop] lemma measurable_railShift (d θ : ℝ) : Measurable (railShift d θ) :=
  (continuous_railShift _ _).measurable

structure Rail (d θ : ℝ) where
  μ : Measure RailPoint
  marginal : MeasurePreserving (fun z => (z.1,z.2.1)) μ (volume.prod gauss)
  invariant : MeasurePreserving (railShift d θ) μ μ

namespace Rail

variable {d θ : ℝ} (R : Rail d θ)

lemma fst : MeasurePreserving Prod.fst R.μ volume := by
  have h := measurePreserving_fst.comp R.marginal
  exact h

instance : SigmaFinite R.μ := R.fst.sigmaFinite

lemma step (n : ℕ) : MeasurePreserving (railShift (n*d) (n*θ)) R.μ R.μ := by
  induction n with
  | zero =>
    have : railShift ((0:ℕ)*d) ((0:ℕ)*θ) = id := by
      funext z; simp [railShift, rot_zero]
    rw [this]
    exact MeasurePreserving.id _
  | succ n ih =>
    have : railShift (n.succ*d) (n.succ*θ) = railShift (n*d) (n*θ) ∘ railShift d θ := by
      funext z
      simp [railShift, add_mul, rot_rot]
      ring
    rw [this]
    exact ih.comp R.invariant

lemma rot_marginal (n : ℕ) :
    MeasurePreserving (fun z => (z.1,(rot (n*θ) z.2).1)) R.μ (volume.prod gauss) := by
  have h := ((measurePreserving_add_right volume (-(n*d))).prod
    (MeasurePreserving.id gauss)).comp (R.marginal.comp (R.step n))
  simpa only [Function.comp_def, Prod.map_apply, railShift, id_eq,
    add_neg_cancel_right] using h

def strip (s : Set ℝ) : Measure RailPoint := R.μ.restrict (Prod.fst ⁻¹' s)

lemma strip_fst {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurePreserving Prod.fst (R.strip s) (volume.restrict s) :=
  R.fst.restrict_preimage hs

lemma strip_univ {s : Set ℝ} (hs : MeasurableSet s) :
    R.strip s Set.univ = volume s := by
  rw [strip, Measure.restrict_apply_univ]
  exact R.fst.measure_preimage hs.nullMeasurableSet

lemma strip_finite {s : Set ℝ} (hs : MeasurableSet s) (hf : volume s ≠ ⊤) :
    IsFiniteMeasure (R.strip s) :=
  ⟨by rw [R.strip_univ hs]; exact hf.lt_top⟩

instance (a b : ℝ) : IsFiniteMeasure (R.strip (Set.Ioc a b)) :=
  R.strip_finite measurableSet_Ioc measure_Ioc_lt_top.ne

lemma strip_rot {s : Set ℝ} (hs : MeasurableSet s) (n : ℕ) :
    MeasurePreserving (fun z => (z.1,(rot (n*θ) z.2).1))
      (R.strip s) ((volume.restrict s).prod gauss) := by
  have h := (R.rot_marginal n).restrict_preimage (hs.preimage measurable_fst)
  rw [show (volume.prod gauss).restrict (Prod.fst ⁻¹' s)
    = (volume.restrict s).prod gauss by
    rw [show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set ℝ) by ext; simp,
      ← Measure.prod_restrict, Measure.restrict_univ]] at h
  exact h

lemma strip_marginal {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurePreserving (fun z => (z.1,z.2.1))
      (R.strip s) ((volume.restrict s).prod gauss) := by
  simpa [rot_zero] using R.strip_rot hs 0

lemma strip_step (n : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurePreserving (railShift (n*d) (n*θ))
      (R.strip ((fun x => x+n*d) ⁻¹' s)) (R.strip s) :=
  (R.step n).restrict_preimage (hs.preimage measurable_fst)

lemma strip_step_Ioc (n : ℕ) (a b : ℝ) :
    MeasurePreserving (railShift (n*d) (n*θ))
      (R.strip (Set.Ioc a b)) (R.strip (Set.Ioc (a+n*d) (b+n*d))) := by
  rw [show Set.Ioc a b = (fun x => x+n*d) ⁻¹' Set.Ioc (a+n*d) (b+n*d) by ext; simp]
  exact R.strip_step n measurableSet_Ioc

end Rail

end OAI.NumberTheory.RankCircuits.Window
