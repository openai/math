module

public import OAI.Yamabe.Manifolds.SpaceParameters
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import OAI.Yamabe.Manifolds.Parametric.HigherDerivatives
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace OAI

/-!
# Parametric interval regularity

A continuous family of functions on an interval is `SmoothOn (n+1)` if the
derivative on the interval is an `SmoothOn n` family.
-/

open Filter Set MeasureTheory
open scoped Topology

public section
namespace Yamabe.Manifolds

variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {n : ℕ∞}

private theorem parametric_prim {p : P} {x : ℝ} {g : P → ℝ → E} (hg : Parametric n g p x) :
    Parametric (n + 1) (fun q t => ∫ r in x..t, g q r) p x := by
  obtain ⟨u, v, huo, hpu, hvo, hxv, huv⟩ := mem_nhds_prod_iff'.mp hg.eventually
  obtain ⟨a, b, hx, hab, hsv⟩ := exists_Icc_mem_subset_of_mem_nhds (hvo.mem_nhds hxv)
  let ρ := projIcc a b (hx.1.trans hx.2)
  let G q (r : ℝ) := g q (ρ r)
  have he q r (hr : r ∈ Icc a b) : G q r = g q r := by
    simp [G, ρ, projIcc_of_mem _ hr]
  let D := u ×ˢ (univ : Set ℝ)
  have hc : ContinuousOn (fun z : P × ℝ => G z.1 z.2) D := by
    intro z hz
    exact ((show Parametric n g z.1 (ρ z.2) from huv (show (z.1, (ρ z.2 : ℝ)) ∈ _ from
      ⟨hz.1, hsv (ρ z.2).property⟩)).continuousAt.comp
      (f := fun z : P × ℝ => (z.1, (ρ z.2 : ℝ)))
      (continuousAt_fst.prodMk (((continuous_subtype_val.comp continuous_projIcc).comp
        continuous_snd).continuousAt))).continuousWithinAt
  let H q (t : ℝ) := ∫ r in x..t, G q r
  -- G is the clipped-in-time version. Its primitive H is continuous,
  -- and agrees locally with the desired primitive.
  have hH : ContinuousOn (fun z : P × ℝ => H z.1 z.2) D := by
    refine continuousOn_iff_continuous_domRestrict.mpr
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun z : D => G z.val.1) ?_
        (continuous_snd.comp continuous_subtype_val))
    exact hc.comp_continuous
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
      (fun z => ⟨z.1.property.1, trivial⟩)
  have hpc : Parametric (n + 1) H p x := by
    let L := ContinuousLinearMap.smulRightL ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ)
    refine (hg.post L.contDiff).of_succ ?_
    filter_upwards [continuousAt_fst (huo.mem_nhds hpu), continuousAt_snd hab] with z hu ht
    have hG : Continuous (G z.1) :=
      hc.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hu, trivial⟩)
    refine ⟨?_, hH.continuousAt ((huo.prod isOpen_univ).mem_nhds ⟨hu, trivial⟩)⟩
    have hd := (hG.integral_hasStrictDerivAt x z.2).hasDerivAt
    rw [he _ _ ht] at hd
    exact hd.hasFDerivAt
  apply hpc.congr
  filter_upwards [continuousAt_snd hab] with z hz
  exact intervalIntegral.integral_congr (fun r hr => he _ r (uIcc_subset_Icc hx hz hr))

private theorem ev_uIcc {I : Set ℝ} (hI : I.OrdConnected) {x} (hx : x ∈ I)
    {p : P} {R : P × ℝ → Prop}
    (h : ∀ᶠ z in 𝓝[univ ×ˢ I] (p,x), R z) :
    ∀ᶠ z in 𝓝[univ ×ˢ I] (p,x), ∀ r ∈ uIcc x z.2, R (z.1,r) := by
  rw [eventually_nhdsWithin_iff] at h ⊢
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨a, b, hx', hab, hsv⟩ := exists_Icc_mem_subset_of_mem_nhds hv
  filter_upwards [continuousAt_fst hu, continuousAt_snd hab] with z hzu hz' hz r hr
  exact huv (show (z.1,r) ∈ u ×ˢ v from ⟨hzu, hsv (uIcc_subset_Icc hx' hz' hr)⟩)
    ⟨trivial, hI.uIcc_subset hx hz.2 hr⟩

theorem SmoothOn_succ_of_ordConnected {I : Set ℝ} (hI : I.OrdConnected)
    {f f' : Param P × ℝ → E} (hf : ContinuousOn f (univ ×ˢ I))
    (hf' : ∀ p t, t ∈ I → HasDerivWithinAt (fun r => f (p,r)) (f' (p,t)) I t)
    (hs : SmoothOn n f' (univ ×ˢ I)) :
    SmoothOn (n + 1) f (univ ×ˢ I) := by
  intro z hz
  rw [smoothWithin_param_iff, insert_eq_of_mem hz]
  filter_upwards [eventually_mem_nhdsWithin]
  rintro ⟨p,x⟩ hx k hk
  have hrep := hs _ hx
  rw [smoothWithin_param_iff, insert_eq_of_mem hx] at hrep
  have hn : ↑(k - 1 : ℕ) ≤ n ∧ (k : ℕ∞) ≤ ↑(k - 1 : ℕ) + 1 := by
    cases k with
    | zero => simp
    | succ k =>
      push_cast at hk
      exact ⟨(ENat.add_le_add_iff_right (by simp)).mp hk, by simp⟩
  obtain ⟨g, hg, he⟩ := hrep.self_of_nhdsWithin hx _ hn.1
  have hc : Continuous (fun q => f (q,x)) :=
    hf.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨trivial, hx.2⟩)
  refine ⟨_, ((parametric_prim hg).mono hn.2).add (Parametric.param (Eventually.of_forall fun _ =>
    hc.continuousAt)), ?_⟩
  -- Check agreement with f on the relative domain by FTC.
  filter_upwards [eventually_mem_nhdsWithin, ev_uIcc hI hx.2 he,
    ev_uIcc hI hx.2 (hg.eventually.filter_mono nhdsWithin_le_nhds)]
  rintro ⟨q,y⟩ hy he' hg'
  have hsub := hI.uIcc_subset hx.2 hy.2
  rw [← eq_sub_iff_add_eq]
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := fun r => f (q,r))
  · exact hf.comp (continuousOn_const.prodMk continuousOn_id)
      (fun r hr => ⟨trivial, hsub hr⟩)
  · intro r hr
    have hr' : r ∈ uIcc x y := ⟨hr.1.le, hr.2.le⟩
    rw [he' r hr']
    exact ((hf' q r (hsub hr')).hasDerivAt
      (mem_of_superset (Icc_mem_nhds hr.1 hr.2) hsub)).hasDerivWithinAt
  · exact ContinuousOn.intervalIntegrable (fun r hr =>
      (hg' r hr).contDiffAt.continuousAt.continuousWithinAt)

theorem SmoothOn_succ_of_interval {a b : ℝ} {f f' : Param P × ℝ → E}
    (hf : ContinuousOn f (univ ×ˢ Icc a b))
    (hf' : ∀ p t, t ∈ Icc a b → HasDerivWithinAt (fun t => f (p,t)) (f' (p,t)) (Icc a b) t)
    (hs : SmoothOn n f' (univ ×ˢ Icc a b)) :
    SmoothOn (n + 1) f (univ ×ˢ Icc a b) :=
  SmoothOn_succ_of_ordConnected ordConnected_Icc hf hf' hs

end Yamabe.Manifolds

end

end OAI
