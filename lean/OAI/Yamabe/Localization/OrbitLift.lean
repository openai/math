module

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import OAI.Yamabe.Localization.LeastSquares

namespace OAI

/-!
# Smoothly lifting a free compact-group action

For v, w near the same x in the free locus and on the same orbit
(not necessarily the orbit of x), there is a unique group element
relating them. It varies smoothly.

Only compactness, infinitesimal and actual freeness, linearity
and a local exponential are needed here, not even group structure.
-/

public section

open Filter Topology
open scoped ContDiff

namespace Yamabe.Localization.InitialSolution.Exact

variable {L V : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [FiniteDimensional ℝ L] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private lemma micro (T : L →L[ℝ] V →L[ℝ] V) (x : V)
    (hinj : Function.Injective (T.flip x)) :
    ∃ ψ : V × V → L, ContDiffAt ℝ ω ψ (x, x) ∧
      ∀ᶠ p in 𝓝 (x, (0 : L)), ψ (p.1, NormedSpace.exp (T p.2) p.1) = p.2 := by
  let A := pinv (T.flip x)
  let H (p : V × V) := (p.1, A (p.2 - p.1))
  let E (p : V × L) := NormedSpace.exp (T p.2)
  let F (p : V × L) := (p.1, A (E p p.1 - p.1))
  let p : V × L := (x, 0)
  have he : HasFDerivAt E (T ∘L ContinuousLinearMap.snd ℝ V L) p := by
    have he : HasFDerivAt NormedSpace.exp (𝕜 := ℝ) 1
        ((fun q : V × L => T q.2) p) := by simpa [p] using hasFDerivAt_exp_zero
    exact he.comp (f := fun q => T q.2) p
      (T.hasFDerivAt.comp (f := Prod.snd) p hasFDerivAt_snd)
  let I := ContinuousLinearEquiv.refl ℝ (V × L)
  have hd : HasFDerivAt F (I : V × L →L[ℝ] V × L) p := by
    refine (hasFDerivAt_fst.prodMk (A.hasFDerivAt.comp (f := fun q => E q q.1 - q.1)
      p ((he.clm_apply hasFDerivAt_fst).sub hasFDerivAt_fst))).congr_fderiv ?_
    symm
    apply ContinuousLinearMap.ext
    intro q
    simp [I, E, p]
    exact Prod.ext rfl (pinv_left hinj _).symm
  have heSm : ContDiff ℝ ω E := by
    have hae : ContDiff ℝ ω (NormedSpace.exp : (V →L[ℝ] V) → V →L[ℝ] V) :=
      contDiff_iff_contDiffAt.mpr fun y => (NormedSpace.exp_analytic y).contDiffAt
    exact hae.comp (T.contDiff.comp contDiff_snd)
  have hf : ContDiffAt ℝ ω F p := by
    apply ContDiff.contDiffAt
    exact contDiff_fst.prodMk (A.contDiff.comp ((heSm.clm_apply contDiff_fst).sub contDiff_fst))
  have hh : ContDiff ℝ ω H :=
    contDiff_fst.prodMk (A.contDiff.comp (contDiff_snd.sub contDiff_fst))
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let φ := hf.localInverse hd hn
  have hφ : ContDiffAt ℝ ω φ (H (x, x)) := by
    have h : H (x, x) = F p := by simp [F, p, E, H]
    rw [h]
    exact hf.to_localInverse hd hn
  refine ⟨fun v => (φ (H v)).2, (hφ.comp (x, x) hh.contDiffAt).snd, ?_⟩
  let e := hf.toOpenPartialHomeomorph F hd hn
  have hp : p ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hd hn
  filter_upwards [e.open_source.mem_nhds hp] with q hq
  exact congrArg Prod.snd (e.left_inv hq)

/-- For faithful orbit through x (both infinitesimally and actually),
solve `act g v = w` smoothly in v, w near x — where solvable. -/
lemma lift_action {G : Type*} [TopologicalSpace G] [CompactSpace G] [One G]
    (act : G → V → V)
    (hc : Continuous (Function.uncurry act))
    (exp : L → G) (lg : G → L)
    (hl : Tendsto lg (𝓝 1) (𝓝 0))
    (he : ∀ᶠ g in 𝓝 1, exp (lg g) = g)
    (T : L →L[ℝ] V →L[ℝ] V)
    (hT : ∀ X v, act (exp X) v = NormedSpace.exp (T X) v)
    (x : V) (hfree : ∀ g, act g x = x → g = 1)
    (hinj : Function.Injective (T.flip x)) :
    ∃ ψ : V × V → L, ContDiffAt ℝ ω ψ (x, x) ∧
      ∀ᶠ q in 𝓝 (x, x), ∀ g, act g q.1 = q.2 → g = exp (ψ q) := by
  obtain ⟨ψ, hs, hi⟩ := micro T x hinj
  refine ⟨ψ, hs, ?_⟩
  suffices hh : ∀ᶠ q in 𝓝 (x, x), ∀ g ∈ (Set.univ : Set G), act g q.1 = q.2 → g = exp (ψ q)
    by simpa using hh
  refine isCompact_univ.eventually_forall_of_forall_eventually fun g _ => ?_
  by_cases hg : act g x = x
  · rw [hfree g hg]
    have ht : Tendsto (fun p : (V × V) × G => (p.1.1, lg p.2))
        (𝓝 ((x, x), 1)) (𝓝 (x, 0)) :=
      continuousAt_fst.fst.prodMk_nhds (hl.comp continuousAt_snd)
    filter_upwards [ht.eventually hi, continuousAt_snd.eventually he] with ⟨⟨v, w⟩, g⟩ hi he
    intro hw
    rw [← hT, he, hw] at hi
    rw [hi, he]
  · have hc' : ContinuousAt (fun p : (V × V) × G => act p.2 p.1.1) ((x, x), g) :=
      (hc.comp (continuous_snd.prodMk continuous_fst.fst)).continuousAt
    filter_upwards [(hc'.sub continuousAt_fst.snd).eventually_ne
      (sub_ne_zero.mpr hg)] with p hp
    exact fun h => False.elim (hp (sub_eq_zero.mpr h))

end Yamabe.Localization.InitialSolution.Exact

end

end OAI
