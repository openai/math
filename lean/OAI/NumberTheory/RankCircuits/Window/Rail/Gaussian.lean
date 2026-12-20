module

public import OAI.NumberTheory.RankCircuits.Window.Rail.Basic
public import OAI.NumberTheory.RankCircuits.Window.Heat.Pair
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


lemma denseAngle {θ : ℝ} (h : Irrational (θ / π)) :
    DenseRange (fun n : ℕ => n • (θ : Angle)) := by
  have : Fact (0 < 2*π) := ⟨by positivity⟩
  change DenseRange (fun n : ℕ => n • (θ : AddCircle (2*π)))
  apply denseRange_zsmul_iff_nsmul.mp
  apply AddCircle.denseRange_zsmul_coe_iff.mpr
  rw [mul_comm, ← div_div]
  exact_mod_cast h.div_natCast (by decide : 2 ≠ 0)

private lemma ext_angle {θ : ℝ} (h : Irrational (θ / π)) (μ ν : Measure RailPoint)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hchar : ∀ (n : ℕ) (a r : ℝ),
      ∫ z, phase (a*z.1 + r*(rot (n*θ) z.2).1) ∂μ =
      ∫ z, phase (a*z.1 + r*(rot (n*θ) z.2).1) ∂ν) :
    μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_apply, charFunDual_apply]
  let a := L (1,0,0)
  let b : ℂ := ⟨L (0,1,0), L (0,0,1)⟩
  let v (φ : Angle) (z : RailPoint) :=
    a*z.1 + ‖b‖*(φ.cos*z.2.1 + φ.sin*z.2.2)
  have eq (z : RailPoint) : L z = v b.arg z := calc
    _ = L (z.1 • (1,0,0) + z.2.1 • (0,1,0) + z.2.2 • (0,0,1)) := by
      congr; ext <;> simp
    _ = _ := by
      rw [map_add, map_add, map_smul, map_smul, map_smul]
      simp [v, mul_add, ← mul_assoc, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
      simp only [a, b]
      ring
  simp_rw [eq]
  let I (ρ : Measure RailPoint) (φ : Angle) := ∫ z, phase (v φ z) ∂ρ
  have hc := Angle.continuous_cos
  have hs := Angle.continuous_sin
  have cont (ρ : Measure RailPoint) [IsFiniteMeasure ρ] : Continuous (I ρ) :=
    continuous_of_dominated (by unfold v; fun_prop)
      (fun _ => .of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
      (integrable_const _) (.of_forall fun _ => by unfold v; fun_prop)
  refine (denseAngle h).induction_on (p := fun φ => I μ φ = I ν φ)
    b.arg (isClosed_eq (cont _) (cont _)) ?_
  intro n
  rw [← Angle.coe_nsmul, nsmul_eq_mul]
  exact hchar n a ‖b‖

lemma Rail.strip_gaussian {d θ : ℝ} (R : Rail d θ) (hirr : Irrational (θ / π))
    {s : Set ℝ} (hs : MeasurableSet s) (hf : volume s ≠ ⊤) :
    R.strip s = (volume.restrict s).prod (gauss.prod gauss) := by
  have := isFiniteMeasure_restrict.mpr hf
  have := R.strip_finite hs hf
  apply ext_angle hirr
  intro n a r
  let g := fun z : ℝ × ℝ => phase (a*z.1 + r*z.2)
  have gm : Measurable g := by unfold g; fun_prop
  exact (int_map (R.strip_rot hs n) g gm.aestronglyMeasurable).trans
    (int_map ((MeasurePreserving.id (volume.restrict s)).prod
      ((pair_snd (n*θ)).comp (pair_mp _))) g gm.aestronglyMeasurable).symm

end OAI.NumberTheory.RankCircuits.Window
