module

public import OAI.Yamabe.Surgery.ToricCorner.ShearTail
public import OAI.Yamabe.Surgery.ToricCorner.BoundsLemmas

namespace OAI

/-! Basic properties of the ray field, including smoothness. -/

public section
noncomputable section
open scoped Matrix ContDiff
open Filter Topology

namespace Yamabe.Surgery.ToricCorner

theorem rayField_flat {a w r} {p : Vec} {corr}
    (hs : speed w (a.ax p) = 0)
    (hc : Real.smoothTransition (2 - r * p 1) = corr) :
    rayField a w r p = tail a (w (a.ax p)) corr 1 p := by
  simp [rayField, hs, hc, ExceptionalProfile.stretchFactor_zero]

theorem rayField_const (a : Seam) (s : ℝ) :
    rayField a (fun _ => s) 0 = tail a s 1 1 :=
  funext fun _ => rayField_flat (by simp [speed]) (by
    apply Real.smoothTransition.one_of_one_le; norm_num)

theorem tail_plain (a : Seam) (s : ℝ) :
    tail a s 0 1 = a.plain s := by
  funext p
  simp [tail, Seam.plain, div_eq_mul_inv]

namespace Shear

/-! An extended formula allowing a real shear amount `A`.
Used to normalize bounds in a singular aspect ratio limit. -/

@[expose] def disp (A s : ℝ) (p : Vec) : ℝ :=
  p 1 + A * shearShift s (p 0)

@[expose] def slope (A s : ℝ) (p : Vec) : ℝ :=
  A * deriv wave (p 0 / s)

@[expose] def accel (A s : ℝ) (p : Vec) : ℝ :=
  A * deriv (deriv wave) (p 0 / s) / s

@[expose] def recipe (A s corr k : ℝ) (p : Vec) : MetricCoefficients :=
  let q := disp A s p
  let m := slope A s p
  let acc := accel A s p
  let u := k / q ^ 2
  MetricCoefficients.pack !![ExceptionalProfile.U s (p 0) - corr * (acc / q) + m^2*u, m*u; m*u, u]
    (ExceptionalProfile.V s (p 0) + Real.log q - corr * ((p 0*m + p 1 - q)/q))

theorem tail_eq_recipe (a : Seam) (s corr k : ℝ) :
    tail a s corr k = recipe a.amt s corr k := rfl

theorem recipe_symm (A s corr k : ℝ) (p : Vec) :
    (recipe A s corr k p).matrix.IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
  {A s corr k : E → ℝ} {p : E → Vec}

theorem disp_smooth (hA : ContDiffAt ℝ ∞ A z) (hs : ContDiffAt ℝ ∞ s z)
    (hp : ContDiffAt ℝ ∞ p z) (hs₀ : 0 < s z) :
    ContDiffAt ℝ ∞ (fun t => disp (A t) (s t) (p t)) z :=
  (contDiffAt_pi.mp hp 1).add (hA.mul (hs.mul
    (wave_contDiff.comp_contDiffAt z ((contDiffAt_pi.mp hp 0).div hs hs₀.ne'))))

private theorem pack_smooth {a b c v : E → ℝ}
    (ha : ContDiffAt ℝ ∞ a z) (hb : ContDiffAt ℝ ∞ b z)
    (hc : ContDiffAt ℝ ∞ c z) (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun t => MetricCoefficients.pack !![a t, b t; b t, c t] (v t)) z := by
  apply ContDiffAt.prodMk _ hv
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hb
  · exact hc

private theorem deriv_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (hf.contDiffAt.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem recipe_smooth (hA : ContDiffAt ℝ ∞ A z) (hs : ContDiffAt ℝ ∞ s z)
    (hc : ContDiffAt ℝ ∞ corr z) (hk : ContDiffAt ℝ ∞ k z) (hp : ContDiffAt ℝ ∞ p z)
    (hs₀ : 0 < s z) (hne : disp (A z) (s z) (p z) ≠ 0) :
    ContDiffAt ℝ ∞ (fun t => recipe (A t) (s t) (corr t) (k t) (p t)) z := by
  have hx := contDiffAt_pi.mp hp 0
  have hy := contDiffAt_pi.mp hp 1
  have hr := hx.div hs hs₀.ne'
  have hU : ContDiffAt ℝ ∞ (fun t => ExceptionalProfile.U (s t) (p t 0)) z :=
    (ExceptionalProfile.j_contDiff.comp_contDiffAt z hr).div (hs.pow 2) (pow_ne_zero _ hs₀.ne')
  have hV : ContDiffAt ℝ ∞ (fun t => ExceptionalProfile.V (s t) (p t 0)) z :=
    (ExceptionalProfile.v_contDiff.comp_contDiffAt z hr).add (hs.log hs₀.ne')
  have hq := disp_smooth hA hs hp hs₀
  have hw : ContDiff ℝ ∞ (deriv wave) := deriv_smooth wave_contDiff
  have hm : ContDiffAt ℝ ∞ (fun t => slope (A t) (s t) (p t)) z :=
    hA.mul (hw.comp_contDiffAt z hr)
  have ha : ContDiffAt ℝ ∞ (fun t => accel (A t) (s t) (p t)) z :=
    (hA.mul ((deriv_smooth hw).comp_contDiffAt z hr)).div hs hs₀.ne'
  have hu := hk.div (hq.pow 2) (pow_ne_zero _ hne)
  exact pack_smooth
    ((hU.sub (hc.mul (ha.div hq hne))).add ((hm.pow 2).mul hu)) (hm.mul hu) hu
    ((hV.add (hq.log hne)).sub (hc.mul ((((hx.mul hm).add hy).sub hq).div hq hne)))

end Shear

open Shear

theorem tail_symm (a : Seam) (s corr k : ℝ) (p : Vec) : (tail a s corr k p).matrix.IsSymm :=
  recipe_symm a.amt s corr k p

theorem rayField_symm (a : Seam) (w : ℝ → ℝ) (r : ℝ) (p : Vec) :
    (rayField a w r p).matrix.IsSymm :=
  tail_symm a _ _ _ p

theorem tail_smooth {a s corr k} {p : Vec} (hs : 0 < s)
    (hq : p 1 + a.amt * shearShift s (p 0) ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ × Vec => tail a z.1 z.2.1 z.2.2.1 z.2.2.2)
      (s,corr,k,p) := by
  simp only [tail_eq_recipe]
  exact recipe_smooth (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hs hq

theorem rayField_smooth {a : Seam} {w : ℝ → ℝ → ℝ} {r D : ℝ} {p : Vec}
    (hw : ContDiffAt ℝ ∞ (Function.uncurry w) (D, a.ax p)) (hs : 0 < w D (a.ax p))
    (hq : p 1 + a.amt * shearShift (w D (a.ax p)) (p 0) ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Vec => rayField a (w z.1) r z.2) (D,p) := by
  have ha : ContDiffAt ℝ ∞ (fun z : ℝ × Vec => a.ax z.2) (D,p) := by
    unfold Seam.ax; fun_prop
  have hval := hw.comp (D,p) (contDiffAt_fst.prodMk ha)
  have hd : ContDiffAt ℝ ∞ (fun z : ℝ × Vec => fderiv ℝ (w z.1) (a.ax z.2)) (D,p) :=
    ContDiffAt.fderiv
      (hw.comp ((D,p),a.ax p) (contDiffAt_fst.fst.prodMk contDiffAt_snd)) ha (by simp)
  have hv : ContDiffAt ℝ ∞ (fun z : ℝ × Vec => speed (w z.1) (a.ax z.2)) (D,p) :=
    (ha.mul (hd.clm_apply contDiffAt_const)).div hval hs.ne'
  simp only [rayField, tail_eq_recipe]
  apply recipe_smooth contDiffAt_const hval (by fun_prop) _ contDiffAt_snd hs hq
  have hk := (ExceptionalProfile.stretchFactor_contDiffAt hs).comp (D,p)
    (hval.prodMk (hv.prodMk (contDiffAt_pi.mp contDiffAt_snd 0)))
  exact hk

theorem rayField_contDiffAt {a : Seam} {w : ℝ → ℝ} {r : ℝ} {p : Vec}
    (hw : ValidPitch w) (hq : p 1 + a.amt * shearShift (w (a.ax p)) (p 0) ≠ 0) :
    ContDiffAt ℝ ∞ (rayField a w r) p :=
  (rayField_smooth (w := fun _ => w) (D := 0)
    (hw.smooth.comp_contDiffAt _ contDiffAt_snd) (hw.pos _) hq).comp p
    (contDiffAt_const.prodMk contDiffAt_id)

end Yamabe.Surgery.ToricCorner

end
end
end OAI

namespace OAI

/-! Diagonal rescaling rule for the shear model. -/

public section
noncomputable section
open scoped Matrix ContDiff
open Filter Topology

namespace Yamabe.Surgery.ToricCorner
namespace Shear

variable {A s X Y : ℝ} {p : Vec}

theorem disp_dil (hx : X ≠ 0) (hy : Y ≠ 0) :
    disp (A * X / Y) (s / X) p = disp A s (dil X Y *ᵥ p) / Y := by
  simp only [disp, shearShift, dil_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show p 0 / (s / X) = X * p 0 / s by rw [div_div_eq_mul_div]; ring]
  field_simp

private theorem pull_matrix {q : ℝ} (hx : X ≠ 0) (hy : Y ≠ 0) (hq : q ≠ 0)
    (u c k a m : ℝ) :
    (dil X Y)ᵀ * !![u - c * (a / q) + m^2 * (k/q^2), m*(k/q^2); m*(k/q^2), k/q^2] * dil X Y =
      !![u * X^2 - c * (a*X^2/Y / (q/Y)) + (m*X/Y)^2 * (k/(q/Y)^2), m*X/Y * (k/(q/Y)^2);
         m*X/Y * (k/(q/Y)^2), k/(q/Y)^2] := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [dil] <;> field_simp

theorem recipe_dil (hx : X ≠ 0) (hy : Y ≠ 0) (hs : s ≠ 0)
    (hq : disp A s (dil X Y *ᵥ p) ≠ 0) (c k : ℝ) :
    (recipe A s c k (dil X Y *ᵥ p)).pull (dil X Y) =
      recipe (A * X / Y) (s / X) c k p := by
  let P := dil X Y *ᵥ p
  have px : P 0 = X * p 0 := by simp [P, dil_mulVec]
  have py : P 1 = Y * p 1 := by simp [P, dil_mulVec]
  have hr : p 0 / (s / X) = P 0 / s := by rw [px]; field_simp
  have hm : slope (A * X / Y) (s / X) p = slope A s P * X / Y := by
    unfold slope; rw [hr]; ring
  have ha : accel (A * X / Y) (s / X) p = accel A s P * X^2 / Y := by
    unfold accel; rw [hr]; field_simp
  have hu : ExceptionalProfile.U (s / X) (p 0) = ExceptionalProfile.U s (P 0) * X^2 := by
    unfold ExceptionalProfile.U; rw [hr]; field_simp
  have hv : ExceptionalProfile.V (s / X) (p 0) = ExceptionalProfile.V s (P 0) - Real.log X := by
    unfold ExceptionalProfile.V; rw [hr, Real.log_div hs hx]; ring
  simp only [recipe, disp_dil hx hy, hm, ha, hu, hv]
  apply MetricCoefficients.ext_matrix
  · rw [MetricCoefficients.pull_matrix, MetricCoefficients.pack_matrix, MetricCoefficients.pack_matrix]
    exact pull_matrix hx hy hq _ _ _ _ _
  · have eq (m q : ℝ) (hne : q ≠ 0) :
        (p 0 * (m*X/Y) + p 1 - q/Y) / (q/Y) = (P 0 * m + P 1 - q) / q := by
      rw [px, py]; field_simp
    simp only [MetricCoefficients.pull, MetricCoefficients.pack, dil_det, Real.log_mul hx hy, Real.log_div hq hy, eq _ _ hq]
    dsimp only [P]
    ring

end Shear

open Shear

theorem tail_dil {a : Seam} {s X : ℝ} {p : Vec} (hx : X ≠ 0) (hs : s ≠ 0)
    (hq : p 1 + a.amt * shearShift (s / X) (p 0) ≠ 0) (corr k : ℝ) :
    pullCoord (dil X X) (tail a s corr k) p = tail a (s / X) corr k p := by
  have he : a.amt * X / X = a.amt := mul_div_cancel_right₀ _ hx
  have hn : disp (a.amt * X / X) (s / X) p ≠ 0 := by rw [he]; exact hq
  rw [disp_dil hx hx, div_ne_zero_iff] at hn
  rw [pullCoord, tail_eq_recipe, recipe_dil hx hx hs hn.1, he, tail_eq_recipe]

end Yamabe.Surgery.ToricCorner

end

end

end OAI
