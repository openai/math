module
public import OAI.Yamabe.Monopole.SpinorLift
public import OAI.Yamabe.Manifolds.Lie.GeneralLinear
public import OAI.Yamabe.Manifolds.Lie.Exponential
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace OAI

/-! # Derivative of the actions -/

public noncomputable section
namespace Yamabe.Monopole.Spinor

open scoped Quaternion Matrix ComplexConjugate

/-! ## Differentiating the tensor representation -/

private theorem hasD_square {A : ℝ → M₂} (A0 : A 0 = 1)
    {x : GaugeAlgebra} (h : ∀ i k, HasDerivAt (fun t => A t i k) (doubleMat 1 x i k) 0)
    (i k : Fin 3) :
    HasDerivAt (fun t => square (A t) i k) (tripMat x i k) 0 := by
  have ha : HasDerivAt (fun t => A t 0 0) (cart 1 x) 0 := h 0 0
  have hb : HasDerivAt (fun t => A t 0 1) (upper 1 x) 0 := h 0 1
  have hc : HasDerivAt (fun t => A t 1 0) (-conj (upper 1 x)) 0 := h 1 0
  have hd : HasDerivAt (fun t => A t 1 1) (-cart 1 x) 0 := h 1 1
  let r := (Real.sqrt 2 : ℂ)
  fin_cases i <;> fin_cases k <;> simp [square, tripMat]
  · simpa [A0, two_mul] using! ha.mul ha
  · simpa [A0] using! (ha.mul hb).const_mul r
  · simpa [A0] using! hb.mul hb
  · simpa [A0] using! (ha.mul hc).const_mul r
  · simpa [A0] using! (ha.mul hd).add (hb.mul hc)
  · simpa [A0] using! (hb.mul hd).const_mul r
  · simpa [A0] using! hc.mul hc
  · simpa [A0] using! (hc.mul hd).const_mul r
  · simpa [A0, two_mul] using! hd.mul hd

private def qincl (i : Fin 3) (x : GaugeAlgebra) : ℍ :=
  ⟨0, x (.inl (i,0)), x (.inl (i,2)), x (.inl (i,1))⟩

private def qcirc (x : GaugeAlgebra) : ℍ := ((Complex.I * x (.inr ()) : ℂ) : ℍ)

private theorem qmat_apply (q : ℍ) :
    Sp1.qmat q = !![Sp1.qa q, Sp1.qb q; -conj (Sp1.qb q), conj (Sp1.qa q)] := rfl

private theorem qmat_qincl (i : Fin 3) (x : GaugeAlgebra) :
    Sp1.qmat (qincl i x) = doubleMat i x := by
  have ha : Sp1.qa (qincl i x) = cart i x := by
    apply Complex.ext <;> simp [cart, qincl]
  have hb : Sp1.qb (qincl i x) = upper i x := by
    apply Complex.ext <;> simp [upper, qincl]
  simp [qmat_apply, doubleMat, ha, hb, cart]

private theorem qmat_qcirc (x : GaugeAlgebra) :
    Sp1.qmat (qcirc x) = chargeMat x := by
  have ha : Sp1.qa (qcirc x) = Complex.I * x (.inr ()) := rfl
  have hb : Sp1.qb (qcirc x) = 0 := rfl
  apply Matrix.ext; intro i k
  fin_cases i <;> fin_cases k <;> simp [qmat_apply, chargeMat, charge, ha, hb]

private theorem hasD_mat {p : ℝ → Sp1} {q : ℍ} {A : M₂}
    (h : HasDerivAt (fun t => (p t : ℍ)) q 0) (hq : Sp1.qmat q = A)
    (i k : Fin 2) : HasDerivAt (fun t => Sp1.mat (p t) i k) (A i k) 0 := by
  have hd := (entry i k).hasFDerivAt.comp_hasDerivAt 0 h
  simpa only [Function.comp_def, entry_eq, hq, Sp1.qmat_coe] using hd

open CoveringGaugeGroup (pr last)

private theorem hasD_gauge {g : ℝ → CoveringGaugeGroup} {x : GaugeAlgebra} (g0 : g 0 = 1)
    (hg : ∀ i, HasDerivAt (fun t => (pr i (g t) : ℍ)) (qincl i x) 0)
    (hd : HasDerivAt (fun t => (Sp1.diag (last (g t)) : ℍ)) (qcirc x) 0) :
    HasDerivAt (fun t => (gaugeLift0 (g t)).toContinuousLinearMap) (act x) 0 := by
  have hp i := hasD_mat (p := fun t => pr i (g t)) (hg i) (qmat_qincl i x)
  have hs := hasD_square (A := fun t => Sp1.mat (pr 1 (g t))) (by simp [g0]) (hp 1)
  have hd' := hasD_mat (p := fun t => Sp1.diag (last (g t))) hd (qmat_qcirc x)
  have h : HasDerivAt (fun t i k => gaugeMatrix (g t) i k) (fun i k => infMat x i k) 0 := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun k => ?_
    rcases i with i|i <;> rcases k with k|k <;>
      simp only [gaugeMatrix_apply, four, infMat, tensor_ll, tensor_lr, tensor_rl, tensor_rr,
        Matrix.add_apply, add_zero]
    · simpa only [g0, map_one, Pi.mul_apply, add_mul] using!
        ((hp 0 i.1 k.1).mul (hp 1 i.2.1 k.2.1)).mul (hp 2 i.2.2 k.2.2)
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · simpa only [g0, map_one, square_one, Pi.mul_apply, add_mul] using!
        ((hp 0 i.1 k.1).mul (hs i.2.1 k.2.1)).mul (hd' i.2.2 k.2.2)
  have hL := opL.hasFDerivAt.comp_hasDerivAt 0 h
  have he (g : CoveringGaugeGroup) :
      (gaugeLift0 g).toContinuousLinearMap = operator (gaugeMatrix g) := by
    ext v : 1; exact gaugeLift0_def ..
  simpa only [he, Function.comp_def, opL_eq, act_def] using hL

open Manifolds

private theorem hSp (x : ImaginaryQuaternion) :
    HasDerivAt (fun t : ℝ => (Sp1.exp (t • x) : ℍ)) (ImaginaryQuaternion.quat x) 0 := by
  simp_rw [Sp1.coe_exp, map_smul]
  simpa using hasDerivAt_exp_smul_const (ImaginaryQuaternion.quat x) (0:ℝ)

private theorem hGauge (x : GaugeAlgebra) :
    HasDerivAt (fun t : ℝ => (gaugeLift (Lie.exp CoveringGaugeGroup (t • x))).toContinuousLinearMap)
      (act x) 0 := by
  simp_rw [gaugeLift_eq]
  apply hasD_gauge
  · rw [zero_smul, Lie.exp_zero]
  · intro i
    have e : qincl i x = ImaginaryQuaternion.quat (GaugeAlgebra.pr i x) := by ext <;> simp [qincl]
    simp only [e, CoveringGaugeGroup.pr_exp, Sp1.lie_exp, map_smul]
    exact hSp _
  · have e : qcirc x = ImaginaryQuaternion.quat (GaugeAlgebra.last x • ImaginaryQuaternion.Z) := by
      ext <;> simp [qcirc, ImaginaryQuaternion.Z, GaugeAlgebra.last_def]
    simp only [e, CoveringGaugeGroup.last_exp, CircleLie.lie_exp, map_smul, Sp1.diag_exp,
      smul_eq_mul, mul_smul]
    rw [← map_smul ImaginaryQuaternion.quat]
    exact hSp _

private theorem hdLie {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    (f : G →G (Spinor ≃L[ℝ] Spinor)) (x : Lie G) :
    HasDerivAt (fun t : ℝ => (f (Lie.exp G (t • x))).toContinuousLinearMap)
      (f.dLie x : Spinor →L[ℝ] Spinor) 0 := by
  simp_rw [f.map_exp, map_smul, Lie.exp_gl]
  simpa using! hasDerivAt_exp_smul_const (f.dLie x : Spinor →L[ℝ] Spinor) (0:ℝ)

theorem dLie_gaugeLift :
    gaugeLift.dLie = act := by
  ext x : 1
  exact (hdLie gaugeLift x).unique (hGauge x)

theorem gaugeLift_exp (x : GaugeAlgebra) :
    (gaugeLift (Lie.exp CoveringGaugeGroup x)).toContinuousLinearMap = NormedSpace.exp (act x) := by
  rw [gaugeLift.map_exp, dLie_gaugeLift, Lie.exp_gl]

theorem dLie_spin (x : ImaginaryQuaternion) : spin.dLie x = scalar (ImaginaryQuaternion.quat x) := by
  apply (hdLie spin x).unique
  have h (p : Sp1) : (spin p).toContinuousLinearMap = scalar (p : ℍ) := by
    ext v : 1; exact spin_def ..
  simp_rw [h, Sp1.lie_exp]
  exact scalar.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (hSp x)

theorem spin_exp (x : ImaginaryQuaternion) :
    (spin (Lie.exp Sp1 x)).toContinuousLinearMap =
      NormedSpace.exp (scalar (ImaginaryQuaternion.quat x)) := by
  rw [spin.map_exp, dLie_spin, Lie.exp_gl]

end Yamabe.Monopole.Spinor

end

end OAI
