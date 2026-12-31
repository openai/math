module

public import OAI.NumberTheory.Langlands.ParamFamily.InductionAPI
public import OAI.NumberTheory.Langlands.ParamFamily.InductionLocalAPI
public import OAI.NumberTheory.Langlands.ParamFamily.EulerAPI
import OAI.NumberTheory.Langlands.FinPlace.Indices
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.ArchFactors
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.Param.Artin
import OAI.NumberTheory.Langlands.Param.ArchInd
import OAI.NumberTheory.Langlands.LocalEulerFactors

public section

open NumberField
open scoped Classical

namespace OAI.NumberTheory.Langlands.ParamFamily

variable {F : Type} [Field F] [NumberField F] {W : FinPlace F → Type}
  [∀ v, Group (W v)] [∀ v, TopologicalSpace (W v)]
  [∀ v, WeilDegree (W v)] [∀ v, UpperRam (W v)]
variable {E : Type} [Field E] [NumberField E] {W' : FinPlace E → Type}
  [∀ v, Group (W' v)] [∀ v, TopologicalSpace (W' v)]
  [∀ v, WeilDegree (W' v)] [∀ v, UpperRam (W' v)]

variable {P : ParamFamily F W} {f : F →+* E} {Q : ParamFamily E W'} (hi : P.IsInduction f Q)

namespace IsInduction

open Langlands

include hi

lemma arch (v : InfinitePlace F) :
    P.euler.arch v = ∑ w : InfinitePlace E with w.comap f = v, Q.euler.arch w := by
  obtain ⟨b,hb,e⟩ := hi.infinite v
  rw [euler_arch, e, Param.shifts_sum,
    Finset.sum_subtype _ (p := fun w : InfinitePlace E ↦ w.comap f = v) (by simp)]
  exact Finset.sum_congr rfl fun w _ ↦ Param.shifts_ind_map ..

lemma augArtin (v : FinPlace F) :
    (P.finite v).augArtin v.Comp =
      ∑ w : {w : FinPlace E // w.restrict f = v}, (Q.finite w).augArtin w.val.Comp := by
  obtain ⟨i,h,e⟩ := hi.finite v
  simp_rw [e, ← fun w ↦ (h w).augArtin (Q.finite w)]
  simp [Param.augArtin, Finset.sum_mul, add_mul, Finset.sum_add_distrib]

lemma logConductor [EulerTheory] (hp : P.CompatibleDim) (hq : Q.CompatibleDim)
    (hu : P.AlmostUnramified) (hu' : Q.AlmostUnramified) :
    P.logConductor = Q.logConductor := by
  have ha := eulerLaws.hasSum_augArtin hp hu
  have hb := eulerLaws.hasSum_augArtin hq hu'
  let e := Equiv.sigmaFiberEquiv (fun w : FinPlace E ↦ w.restrict f)
  have hc := e.summable_iff.mpr hb.summable
  simp only [Function.comp_def] at hc
  rw [← ha.tsum_eq, ← hb.tsum_eq, ← e.tsum_eq, hc.tsum_sigma]
  exact tsum_congr fun v ↦ by rw [hi.augArtin, tsum_fintype]; rfl

omit hi

lemma q_pow {v : FinPlace F} {w : FinPlace E} (h : w.restrict f = v) :
    v.q ^ resDegree v.Comp w.Comp = w.q := by
  let := f.toAlgebra
  change w.restrict (algebraMap F E) = v at h
  rw [FinPlace.resDegree_comp h, FinPlace.q_pow_inertiaDeg h]

open scoped Langlands.Place.CompAlgebra in
private lemma aug (hQ : Q.CompatibleDim)
    {v : FinPlace F} {w : FinPlace E} (h : w.restrict f = v) :
    let r : ℝ := resDegree v.Comp w.Comp
    (Q.finite w).augArtin w.Comp =
      (r * diffExp v.Comp w.Comp * Q.dim + r * (Q.finite w).artin
        + (ramIndex v.Comp w.Comp * r) * Q.dim * absDiffExp v.Comp) * v.logNorm := by
  let := f.toAlgebra
  have : Fact (w.restrict (algebraMap F E) = v) := ⟨h⟩
  dsimp only
  rw [Param.augArtin, absDiffExp_tower v.Comp w.Comp, hQ.finite, FinPlace.resCard_comp,
    ← q_pow h, Nat.cast_pow, Real.log_pow, FinPlace.logNorm]
  push_cast
  ring

private lemma sum_degree (f : F →+* E) (v : FinPlace F) :
    ∑ w : {w : FinPlace E // w.restrict f = v},
      (ramIndex v.Comp w.val.Comp : ℝ) * resDegree v.Comp w.val.Comp = f.degree := by
  norm_cast
  let := f.toAlgebra
  change ∑ w : {w : FinPlace E // w.restrict (algebraMap F E) = v}, _ = Module.finrank F E
  rw [← v.sum_ramIdx_mul_inertiaDeg E]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [FinPlace.resDegree_comp w.property, FinPlace.ramIndex_comp w.property]

include hi in
lemma artin' (hP : P.CompatibleDim) (hQ : Q.CompatibleDim)
    (hdim : P.dim = f.degree * Q.dim)
    (v : FinPlace F) :
    (P.finite v).artin =
      (∑ w ∈ v.over f, (resDegree v.Comp w.Comp : ℝ) * diffExp v.Comp w.Comp) * Q.dim +
      ∑ w ∈ v.over f, resDegree v.Comp w.Comp * (Q.finite w).artin := by
  have h := hi.augArtin v
  rw [Param.augArtin, hP.finite, hdim, Nat.cast_mul, FinPlace.resCard_comp,
    ← FinPlace.logNorm] at h
  simp only [show ∀ w : {w : FinPlace E // w.restrict f = v},
    (Q.finite w).augArtin w.val.Comp = _ from fun w ↦ aug hQ w.property,
    ← Finset.sum_mul, Finset.sum_add_distrib, sum_degree] at h
  simpa only [Finset.sum_subtype (v.over f) (p := fun w ↦ w.restrict f = v) (by simp)]
    using add_right_cancel (mul_right_cancel₀ v.logNorm_pos.ne' h)

private lemma local_eval (P : ParamFamily F W) (v) (s : ℂ) :
    (P.euler.localFinite v)⁻¹ s = (P.finite v).euler.eval ((v.q : ℂ) ^ (-s)) := by
  simp only [MerUnits.inv_apply, EulerData.localFinite_apply, euler_roots, inv_inv,
    Param.eval_euler]

include hi in
open Polynomial in
lemma localFinite [InductionLocalAPI] (hq : ∀ v, WeilDegree.q (W v) = v.q)
    (hq' : ∀ v, WeilDegree.q (W' v) = v.q)
    (v : FinPlace F) :
    P.euler.localFinite v = ∏ w ∈ v.over f, Q.euler.localFinite w := by
  rw [← inv_inj, ← Finset.prod_inv_distrib]
  ext s
  rw [MerUnits.prod_apply, local_eval, hi.euler_poly hq hq', eval_prod]
  · refine Finset.prod_congr rfl fun w hw ↦ ?_
    have he : w.restrict f = v := by simpa using hw
    rw [local_eval, eval_comp, eval_pow, eval_X, ← Complex.cpow_nat_mul,
      Complex.natCast_cpow_natCast_mul, ← Nat.cast_pow, q_pow he]
  · intro w _
    rw [MerUnits.ord_inv, Left.nonneg_neg_iff]
    exact EulerData.ord_localFinite_nonpos ..

end IsInduction

lemma inductionTheory [EulerTheory] [InductionLocalAPI] : InductionTheory where
  isInduction_euler hi hP hQ hu hu' hq hq' :=
    ⟨hi.localFinite hq hq', hi.arch, congrArg Real.exp (hi.logConductor hP hQ hu hu')⟩

end OAI.NumberTheory.Langlands.ParamFamily
