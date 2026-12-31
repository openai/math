module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof.PuSteps
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof.StrictInput.StrictAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof.Reflect.ReflectAPI
public import OAI.NumberTheory.Langlands.ParamFamily.EulerAPI
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
public import OAI.NumberTheory.Langlands.BZ.Classification
public import OAI.NumberTheory.Langlands.FiniteRS.API
public import OAI.NumberTheory.Langlands.FiniteRS.PairAPI
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Endpoint.EndpointPoles
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CompareFE
import OAI.NumberTheory.Langlands.BZBridge
import OAI.NumberTheory.Langlands.EulerBasic
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.LocalEulerFactors
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# Finite local L-comparison in the strict × tempered case

As in pu:reflect, local poles are left of the critical line.
Thus L and the reflected dual have disjoint poles, so we can recover
L from gamma divisors. Here splitting local by local after separating
places (gamma divisors instead of the L-divisors of pu:reflect), so
it suffices that the second input is tempered *at this place*.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof

open _root_.NumberField
open Endpoint BZ FiniteRS MerUnits

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [HasCoeff K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} {N : ℕ∞}
  [AllClassification] [FiniteRS.Theory] [FiniteRS.PairTheory]

lemma split_local {v : FinPlace F} {x y : Irr v.Comp} (hx : Strict x) (hy : y.Tempered)
    {ψ : AddCharacter v.Comp} (hψ : ψ ≠ 1)
    {D : EulerData F} (hD : D.Tempered) (hn : 0 ∉ D.roots v)
    (h : ∀ s, (pairGamma ψ x y).ord s = (ratio D (.finite v)).ord s) :
    D.roots v = pairRoots x y := by
  refine roots_of_ord v.one_lt_q hn (PairRoots.zero_notMem _ _) fun s ↦ ?_
  have e : pairL x y = ofRoots v.q (pairRoots x y) := by rw [pairL, v.resCard_comp]
  rw [← e]
  change (D.localFinite v).ord s = _
  rcases le_or_gt (1/2) s.re with hs | hs
  · rw [ord_right_half hx hy hs, hD.growth.ord_localFinite v (by linarith)]
  · have hr : 1/2 ≤ (1 - s).re := by rw [Complex.sub_re, Complex.one_re]; linarith
    specialize h s
    rw [pairGamma_eq, ord_div, ord_mul, (PairFactors.degree hψ x y).ord,
      ord_reflect, ord_right_half hx.dual (tempered_dual hy) hr, zero_add,
      ratio, ord_div, ord_reflect, EulerData.localFactor_finite, EulerData.localFactor_finite,
      hD.bar.growth.ord_localFinite v (by linarith), sub_right_inj] at h
    exact h.symm

public theorem reflect_roots [ParamFamily.EulerTheory] [HasNonarchAdmissibility]
    (hg : GammaLaw K ι N)
    (hs : ∀ v : FinPlace F, stdCharacter v.Comp ≠ 1)
    (hp : StrictInput F N) : Reflect K ι N := by
  intro n m _ _ hn hm π τ v ht
  have hb := strict (π.loc (.finite v)).unitarizable_toIrr (hp v hn π)
  let X := coeff K ι π * coeff K ι τ
  refine split_local hb ht (hs v) ?_ ?_ (fun s ↦ ?_)
  · exact ParamFamily.eulerLaws.tempered X.toParam.fullFamily_compatibleDim
      X.unitary_toParam.fullFamily
  · exact Param.zero_notMem_eulerRoots _
  · rw [← RS.pairGamma_nonarch, hg.pair hn hm]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof
