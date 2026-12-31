module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Fourth moment of a centered real Gaussian. -/

namespace OAI.Probability.Langlands

open MeasureTheory ProbabilityTheory

private theorem deriv_four {a : ℝ} {f : ℝ → ℝ} (hz : f 0 = 1)
    (h : ∀ x, HasDerivAt f (f x * (a*x)) x) :
    iteratedDeriv 4 f 0 = 3 * a^2 := by
  let g := fun x => a*x
  have hg (x) : HasDerivAt g a x := by simpa using (hasDerivAt_id' x).const_mul a
  let u := fun x => f x * g x
  let v := fun x => u x * g x + f x * a
  let w := fun x => (v x * g x + u x * a) + u x * a
  have hu (x) : HasDerivAt u (v x) x := (h x).mul (hg x)
  have hv (x) : HasDerivAt v (w x) x :=
    ((hu x).mul (hg x)).add ((h x).mul_const a)
  have hd : deriv f = u := funext fun x => (h x).deriv
  have hd' : deriv u = v := funext fun x => (hu x).deriv
  have hd'' : deriv v = w := funext fun x => (hv x).deriv
  have hw : HasDerivAt w (w 0 * g 0 + v 0 * a + v 0 * a + v 0 * a) 0 :=
    (((hv 0).mul (hg 0)).add ((hu 0).mul_const a)).add ((hu 0).mul_const a)
  rw [iteratedDeriv_succ', hd, iteratedDeriv_succ', hd', iteratedDeriv_succ', hd'',
    iteratedDeriv_one, hw.deriv]
  simp [g,v,hz]; ring

public theorem integral_pow_four_gaussianReal (v : NNReal) :
    (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v) = 3 * (v : ℝ)^2 := by
  have he : iteratedDeriv 4 (mgf (fun x => x) (gaussianReal 0 v)) 0 =
      ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v := iteratedDeriv_mgf_zero (by simp) _
  rw [← he, mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add]
  apply deriv_four (by simp)
  intro x
  have : HasDerivAt (fun t => (v:ℝ)*t^2/2) ((v:ℝ)*x) x := by
    convert! (((hasDerivAt_id' x).pow 2).const_mul (v:ℝ)).div_const 2 using 1
    ring
  exact this.exp

end OAI.Probability.Langlands
