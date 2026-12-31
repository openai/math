module

public import Mathlib.Topology.Algebra.PontryaginDual
import OAI.GroupTheory.Langlands.RealCharacter
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Real characters with the compact-open topology
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CharApprox

open GroupTheory.Langlands

open Multiplicative

def realFreq : Multiplicative ℝ →ₜ* PontryaginDual (Multiplicative ℝ) where
  toFun t := {
    toFun x := Circle.exp (t.toAdd * x.toAdd)
    map_one' := by simp
    map_mul' x y := by rw [toAdd_mul, mul_add, Circle.exp_add]
    continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul
      (show Continuous toAdd from continuous_id)) }
  map_one' := DFunLike.ext _ _ fun x ↦ by
    change Circle.exp (0 * x.toAdd) = 1
    rw [zero_mul, Circle.exp_zero]
  map_mul' t s := DFunLike.ext _ _ fun x ↦ by
    change Circle.exp ((t.toAdd + s.toAdd) * x.toAdd) =
      Circle.exp (t.toAdd * x.toAdd) * Circle.exp (s.toAdd * x.toAdd)
    rw [add_mul, Circle.exp_add]
  continuous_toFun := ContinuousMonoidHom.continuous_of_continuous_uncurry _
    (Circle.exp.continuous.comp
      (((show Continuous toAdd from continuous_id).comp continuous_fst).mul
        ((show Continuous toAdd from continuous_id).comp continuous_snd)))

lemma coe_realFreq (t x) :
    (realFreq t x : ℂ) = Complex.exp (t.toAdd * Complex.I * x.toAdd) := by
  change (Circle.exp _ : ℂ) = _
  rw [Circle.coe_exp, Complex.ofReal_mul, mul_right_comm]

lemma realFreq_surjective : Function.Surjective realFreq := by
  intro χ
  obtain ⟨s, hs⟩ := real_character (fun x ↦ (χ (.ofAdd x) : ℂ))
    (continuous_subtype_val.comp ((map_continuous χ).comp
      (show Continuous ofAdd from continuous_id)))
    (by simp) (fun x y ↦ by simp)
  have hs0 : s.re = 0 := by
    have h := congrArg norm (hs 1)
    rw [Circle.norm_coe, Complex.ofReal_one, mul_one, Complex.norm_exp] at h
    exact Real.exp_injective (h.symm.trans Real.exp_zero.symm)
  have he : ↑s.im * Complex.I = s := by
    simpa only [hs0, Complex.ofReal_zero, zero_add] using Complex.re_add_im s
  refine ⟨.ofAdd s.im, DFunLike.ext _ _ fun x ↦ Subtype.ext ?_⟩
  change (realFreq _ x : ℂ) = _
  rw [coe_realFreq, toAdd_ofAdd, he]
  exact (hs x.toAdd).symm

lemma realFreq_open : IsOpenMap realFreq :=
  realFreq.toMonoidHom.isOpenMap_of_sigmaCompact realFreq_surjective (map_continuous realFreq)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CharApprox
