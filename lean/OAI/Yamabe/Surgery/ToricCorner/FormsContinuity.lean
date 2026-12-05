module

public import OAI.Yamabe.Surgery.ToricCorner.FormsPullback

namespace OAI

@[expose] public section

noncomputable section
open scoped Matrix
namespace Yamabe.Surgery.ToricCorner

section
variable {X : Type*} [TopologicalSpace X]
  {x : X} {d : X → MetricCoefficients} {v : X → Vec}

theorem continuousAt_inv_entry (hd : ContinuousAt d x) (hg : (d x).IsPositive) (i j : Fin 2) :
    ContinuousAt (fun y => (d y).matrix⁻¹ i j) x := by
  have hh : ContinuousAt (fun y => (d y).matrix.det) x :=
    (det_contDiff (n := 1)).continuous.continuousAt.comp hd
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two, Matrix.smul_apply]
  apply (hh.inv₀ hg.det_pos.ne').smul
  fin_cases i <;> fin_cases j <;> simp [MetricCoefficients.matrix] <;> fun_prop

theorem continuousAt_mulVec (hd : ContinuousAt d x) (hv : ContinuousAt v x) :
    ContinuousAt (fun y => (d y).matrix *ᵥ v y) x := by
  rw [continuousAt_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, MetricCoefficients.matrix, Matrix.of_apply]
  have a := continuousAt_pi.mp (continuousAt_pi.mp hd.fst i)
  have b := continuousAt_pi.mp hv
  exact ((a 0).mul (b 0)).add ((a 1).mul (b 1))

theorem continuousAt_dual (hd : ContinuousAt d x) (hv : ContinuousAt v x)
    (hg : (d x).IsPositive) : ContinuousAt (fun y => (d y).angularNorm (v y)) x := by
  simp only [MetricCoefficients.angularNorm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have a := continuousAt_inv_entry hd hg
  have b := continuousAt_pi.mp hv
  have c (i : Fin 2) := (b i).mul (((a i 0).mul (b 0)).add ((a i 1).mul (b 1)))
  exact ((c 0).add (c 1)).sqrt

end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Vec → MetricCoefficients} {x : E × Vec}

theorem continuousAt_grad2 {u : E → Vec → ℝ}
    (hu : ContDiffAt ℝ 1 (Function.uncurry u) x) :
    ContinuousAt (fun y : E × Vec => grad2 (u y.1) y.2) x := by
  have hm : ContDiffAt ℝ 0 (fun y : E × Vec => fderiv ℝ (u y.1) y.2) x := by
    apply ContDiffAt.fderiv (n := 1)
    · exact hu.comp (f := fun z : (E × Vec) × Vec => (z.1.1, z.2)) (x,x.2) (by fun_prop)
    · fun_prop
    · simp
  rw [continuousAt_pi]
  intro i
  exact hm.continuousAt.clm_apply continuousAt_const

theorem continuousAt_curlVec (hf : ContDiffAt ℝ 1 (Function.uncurry f) x) :
    ContinuousAt (fun y : E × Vec => curlVec (f y.1) y.2) x := by
  rw [continuousAt_pi]
  intro i
  have h (j : Fin 2) := continuousAt_pi.mp
    (continuousAt_grad2 (u := fun e v => (f e v).1 i j)
      ((contDiffAt_pi.mp (contDiffAt_pi.mp hf.fst i) j)))
  exact (h 1 0).sub (h 0 1)

theorem continuousAt_P_family (hf : ContDiffAt ℝ 1 (Function.uncurry f) x)
    (hg : (f x.1 x.2).IsPositive) :
    ContinuousAt (fun y : E × Vec => normalizedCurl (f y.1) y.2) x :=
  (continuousAt_dual hf.continuousAt (continuousAt_curlVec hf) hg).div
    ((det_contDiff.comp_contDiffAt x hf).continuousAt.sqrt) (Real.sqrt_pos.mpr hg.det_pos).ne'

theorem continuousAt_defectNorm_family (hf : ContDiffAt ℝ 1 (Function.uncurry f) x)
    (hg : (f x.1 x.2).IsPositive) :
    ContinuousAt (fun y : E × Vec => defectNorm (f y.1) y.2) x :=
  continuousAt_dual hf.continuousAt
    ((continuousAt_grad2 (u := fun e v => (f e v).2) hf.snd).sub
      (continuousAt_mulVec hf.continuousAt continuous_snd.continuousAt)) hg

theorem continuousAt_logWeightGradientNorm_family (hf : ContDiffAt ℝ 1 (Function.uncurry f) x)
    (hg : (f x.1 x.2).IsPositive) :
    ContinuousAt (fun y : E × Vec => logWeightGradientNorm (f y.1) y.2) x :=
  continuousAt_dual hf.continuousAt
    (continuousAt_grad2 (u := fun e v => (f e v).logWeight)
      (hg.logWeight_contDiffAt.comp x hf)) hg

end

variable {f : Vec → MetricCoefficients} {x : Vec}

theorem continuousAt_P (hf : ContDiffAt ℝ 1 f x) (hg : (f x).IsPositive) :
    ContinuousAt (normalizedCurl f) x := by
  have hs : ContDiffAt ℝ 1 (Function.uncurry (fun _ : Vec => f)) (x,x) :=
    hf.comp (f := Prod.snd) _ (by fun_prop)
  exact (continuousAt_P_family hs hg).comp (f := fun y => (y,y)) (by fun_prop)

theorem continuousAt_defectNorm (hf : ContDiffAt ℝ 1 f x) (hg : (f x).IsPositive) :
    ContinuousAt (defectNorm f) x := by
  have hs : ContDiffAt ℝ 1 (Function.uncurry (fun _ : Vec => f)) (x,x) :=
    hf.comp (f := Prod.snd) _ (by fun_prop)
  exact (continuousAt_defectNorm_family hs hg).comp (f := fun y => (y,y)) (by fun_prop)

theorem continuousAt_logWeightGradientNorm (hf : ContDiffAt ℝ 1 f x) (hg : (f x).IsPositive) :
    ContinuousAt (logWeightGradientNorm f) x := by
  have hs : ContDiffAt ℝ 1 (Function.uncurry (fun _ : Vec => f)) (x,x) :=
    hf.comp (f := Prod.snd) _ (by fun_prop)
  exact (continuousAt_logWeightGradientNorm_family hs hg).comp (f := fun y => (y,y)) (by fun_prop)

end Yamabe.Surgery.ToricCorner

end

end

end OAI
