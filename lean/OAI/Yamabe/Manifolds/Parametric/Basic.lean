module

public import OAI.Yamabe.Manifolds.Parametric.SpatialDerivatives
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace OAI

/-!
# Spatial smoothness with continuous dependence on parameters
-/

open Filter
open scoped Topology

namespace Yamabe.Manifolds.Parametric

variable {P Q E F G : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {n : ℕ∞} {f : P → E → F} {p : P} {x : E}

public theorem contDiffAt (h : Parametric n f p x) : ContDiffAt ℝ n (f p) x :=
  h.self_of_nhds.1

public theorem continuousAt_iteratedFDeriv (h : Parametric n f p x) {m : ℕ} (hm : ↑m ≤ n) :
    ContinuousAt (fun y : P × E => iteratedFDeriv ℝ m (f y.1) y.2) (p, x) :=
  h.self_of_nhds.2 m hm

public theorem continuousAt (h : Parametric n f p x) :
    ContinuousAt (fun y : P × E => f y.1 y.2) (p, x) := by
  have h0 := h.continuousAt_iteratedFDeriv (m := 0) (by simp)
  simp_rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply] at h0
  exact (continuousMultilinearCurryFin0 ℝ E F).symm.toHomeomorph.isInducing.continuousAt_iff.mpr h0

public theorem eventually (h : Parametric n f p x) : ∀ᶠ y in 𝓝 (p, x), Parametric n f y.1 y.2 :=
  eventually_eventually_nhds.mpr h

public theorem mono (h : Parametric n f p x) {m : ℕ∞} (hm : m ≤ n) : Parametric m f p x := by
  filter_upwards [h] with _ hy
  exact ⟨hy.1.of_le (by exact_mod_cast hm), fun _ hk => hy.2 _ (hk.trans hm)⟩

public theorem of_contDiffNear {g : E → F} (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n g y) :
    Parametric n (fun _ => g) p x := by
  filter_upwards [continuousAt_snd.eventually h] with y hy
  exact ⟨hy, fun _ hm =>
    (hy.continuousAt_iteratedFDeriv (by exact_mod_cast hm)).comp continuousAt_snd⟩

public theorem of_contDiff {g : E → F} (h : ContDiff ℝ n g) :
    Parametric n (fun _ => g) p x :=
  of_contDiffNear (Eventually.of_forall fun _ => h.contDiffAt)

public theorem id : Parametric n (fun _ y => y) p x :=
  of_contDiff contDiff_id

public theorem param {g : P → F} (h : ∀ᶠ q in 𝓝 p, ContinuousAt g q) :
    Parametric n (fun q _ => g q) p x := by
  filter_upwards [continuousAt_fst.eventually h] with y hy
  refine ⟨contDiff_const.contDiffAt, ?_⟩
  rintro (_ | k) _
  · simp_rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.continuousAt.comp
      (hy.comp continuousAt_fst)
  · simp_rw [iteratedFDeriv_succ_const, Pi.zero_apply]
    exact continuousAt_const

public theorem const {c : F} : Parametric n (fun _ _ => c) p x :=
  of_contDiff contDiff_const

public theorem reparam {q : Q} {φ : Q → P} (hf : Parametric n f (φ q) x)
    (hφ : ∀ᶠ b in 𝓝 q, ContinuousAt φ b) :
    Parametric n (fun b => f (φ b)) q x := by
  filter_upwards [(hφ.self_of_nhds.prodMap continuousAt_id).eventually hf,
    continuousAt_fst.eventually hφ] with y hy hφy
  exact ⟨hy.1, fun _ hm => (hy.2 _ hm).comp (hφy.prodMap continuousAt_id)⟩

private theorem compIter {g : P → F → G} (hg : Parametric n g p (f p x)) (hf : Parametric n f p x)
    {m : ℕ} (hm : ↑m ≤ n) :
    ContinuousAt (fun y : P × E => iteratedFDeriv ℝ m (g y.1 ∘ f y.1) y.2) (p, x) := by
  let a (y : P × E) := ftaylorSeries ℝ (f y.1) y.2
  let b (y : P × E) := ftaylorSeries ℝ (g y.1) (f y.1 y.2)
  have hj := continuousAt_fst.prodMk hf.continuousAt
  refine (show ContinuousAt (fun y => (b y).taylorComp (a y) m) (p, x) from ?_).congr ?_
  · -- As in Mathlib's Taylor series composition theorem, each partition term is
    -- a continuous operation on derivatives up to m.
    apply tendsto_finsetSum
    intro c _
    let B := c.compAlongOrderedFinpartitionL ℝ E F G
    let bi (y : P × E) := b y c.length
    let ai (y : P × E) i := a y (c.partSize i)
    have hb : ContinuousAt bi (p, x) := by
      change ContinuousAt ((fun z : P × F => iteratedFDeriv ℝ c.length (g z.1) z.2)
        ∘ (fun y : P × E => (y.1, f y.1 y.2))) (p, x)
      apply ContinuousAt.comp _ hj
      exact hg.continuousAt_iteratedFDeriv ((Nat.cast_le.mpr c.length_le).trans hm)
    have ha : ContinuousAt ai (p, x) :=
      continuousAt_pi.mpr fun i =>
        hf.continuousAt_iteratedFDeriv
          ((Nat.cast_le.mpr (c.partSize_le i)).trans hm)
    exact B.continuous_uncurry_of_multilinear.continuousAt.comp (hb.prodMk ha)
  · filter_upwards [hf, hj.eventually hg] with y hfy hgy
    exact (iteratedFDeriv_comp hgy.1 hfy.1 (by exact_mod_cast hm)).symm

public theorem comp {g : P → F → G} (hg : Parametric n g p (f p x)) (hf : Parametric n f p x) :
    Parametric n (fun q y => g q (f q y)) p x := by
  filter_upwards [hf.eventually,
      (continuousAt_fst.prodMk hf.continuousAt).eventually hg.eventually] with y hfy hgy
  exact ⟨hgy.contDiffAt.comp _ hfy.contDiffAt, fun _ hm => compIter hgy hfy hm⟩

public theorem add {g : P → E → F} (hf : Parametric n f p x) (hg : Parametric n g p x) :
    Parametric n (fun q y => f q y + g q y) p x := by
  filter_upwards [hf.eventually, hg.eventually] with y hfy hgy
  refine ⟨hfy.contDiffAt.add hgy.contDiffAt, fun m hm =>
    ((hfy.continuousAt_iteratedFDeriv hm).add (hgy.continuousAt_iteratedFDeriv hm)).congr ?_⟩
  filter_upwards [hfy, hgy] with z hfz hgz
  exact (iteratedFDeriv_add_apply (hfz.1.of_le (by exact_mod_cast hm))
    (hgz.1.of_le (by exact_mod_cast hm))).symm

public theorem prodMk {g : P → E → G} (hf : Parametric n f p x) (hg : Parametric n g p x) :
    Parametric n (fun q y => (f q y, g q y)) p x := by
  simpa only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk, add_zero, zero_add] using
    ((of_contDiff (ContinuousLinearMap.inl ℝ F G).contDiff).comp hf).add
      ((of_contDiff (ContinuousLinearMap.inr ℝ F G).contDiff).comp hg)

public theorem pi {ι : Type*} [Fintype ι] {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, NormedSpace ℝ (H i)] {g : P → E → ∀ i, H i}
    (hg : ∀ i, Parametric n (fun q y => g q y i) p x) :
    Parametric n g p x := by
  classical
  have aux (t : Finset ι) : Parametric n (fun q y => ∑ i ∈ t, Pi.single i (g q y i)) p x := by
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (const (c := (0 : ∀ i, H i)))
    | @insert i t hit ih =>
      simp_rw [Finset.sum_insert hit]
      exact ((of_contDiff (ContinuousLinearMap.single ℝ H i).contDiff).comp (hg i)).add ih
  simpa only [Finset.univ_sum_single] using aux Finset.univ

public theorem congr {g : P → E → F} (hf : Parametric n f p x)
    (he : ∀ᶠ y in 𝓝 (p, x), f y.1 y.2 = g y.1 y.2) :
    Parametric n g p x := by
  have he' : ∀ᶠ y in 𝓝 (p, x), f y.1 =ᶠ[𝓝 y.2] g y.1 :=
    he.eventually_nhds.mono fun y hy =>
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hy
  filter_upwards [hf.eventually, he'.eventually_nhds] with y hfy hy
  refine ⟨hfy.contDiffAt.congr_of_eventuallyEq hy.self_of_nhds.symm, fun m hm =>
    (hfy.continuousAt_iteratedFDeriv hm).congr ?_⟩
  filter_upwards [hy] with z hz
  exact (hz.iteratedFDeriv _ _).self_of_nhds

public theorem fderiv (hf : Parametric n f p x) {k : ℕ∞} (hk : k + 1 ≤ n) :
    Parametric k (fun q => fderiv ℝ (f q)) p x := by
  filter_upwards [hf.eventually] with y hy
  refine ⟨hy.contDiffAt.fderiv_right (by exact_mod_cast hk), fun m hm => ?_⟩
  have hm' : (↑(m + 1) : ℕ∞) ≤ n := by
    push_cast
    exact (add_le_add_left hm 1).trans hk
  have hc := hy.continuousAt_iteratedFDeriv hm'
  simp_rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply] at hc
  exact (continuousMultilinearCurryRightEquiv' ℝ m E F).symm.toHomeomorph.isInducing.continuousAt_iff.mpr hc

public theorem of_eventually_nat
    (h : ∀ᶠ y in 𝓝 (p, x), ∀ k : ℕ, ↑k ≤ n → Parametric k f y.1 y.2) :
    Parametric n f p x := by
  filter_upwards [h] with y hy
  refine ⟨?_, fun k hk => (hy k hk).continuousAt_iteratedFDeriv le_rfl⟩
  cases n
  · exact contDiffAt_infty.mpr fun k => by
      exact_mod_cast (hy k le_top).contDiffAt
  · exact (hy _ le_rfl).contDiffAt

end Yamabe.Manifolds.Parametric

end OAI
