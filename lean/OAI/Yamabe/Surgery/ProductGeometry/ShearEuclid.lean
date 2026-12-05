module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.Analysis.LocalFlow.Existence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace OAI

/-!
# Euclidean ODE input for seam shears
-/

/-!
## Local smooth flows in finite dimensions

The local-existence input to the manifold flow construction. Repackage
the smooth-dependence result in the recognition library for autonomous
equations in finite dimensions with smoothness only locally.
-/

namespace Yamabe.Surgery.ProductGeometry.Shear

open Filter Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {V : E → E} {x : E}

private theorem extend (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ V y) :
    ∃ W : E → E, ContDiff ℝ ∞ W ∧ W =ᶠ[𝓝 x] V := by
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let b : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun y => b y • V y, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ tsupport b
    · rw [b.tsupport_eq] at hy
      exact b.contDiff.contDiffAt.smul (hb hy)
    refine (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_closure.isOpen_compl).eventually_mem hy] with z hz
    exact (congrArg (· • V z) (image_eq_zero_of_notMem_tsupport hz)).trans (zero_smul _ _)
  · filter_upwards [b.eventuallyEq_one] with z hz
    exact (congrArg (· • V z) hz).trans (one_smul _ _)

open Analysis.LocalFlow in
/-- Local flow simultaneously smooth near `(0,x)`. -/
public theorem local_flow (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ V y) :
    ∃ F : ℝ × E → E, ∀ᶠ p in 𝓝 (0,x),
      ContDiffAt ℝ ∞ F p ∧ F (0,p.2) = p.2 ∧
      HasDerivAt (fun s => F (s,p.2)) (V (F p)) p.1 := by
  obtain ⟨W, hW, eq⟩ := extend h
  let i (y : E) : InitialData E E := (0, 0, y)
  obtain ⟨R⟩ := exists_smooth_local_solution (W := fun z => W z.2.2) (hW.comp (by fun_prop)) (i x)
  let G (p : ℝ × E) := R.solution (i p.2, p.1)
  have hev : ∀ᶠ p in 𝓝 (0,x), ContDiffAt ℝ ∞ G p ∧ G (0,p.2)=p.2 ∧
      HasDerivAt (fun s => G (s,p.2)) (W (G p)) p.1 := by
    filter_upwards [
      (show ContinuousAt (fun p : ℝ × E => i p.2) (0,x) by unfold i; fun_prop).eventually
        (R.isOpen_domain.eventually_mem R.mem_domain),
      continuousAt_fst.eventually (Ioo_mem_nhds (neg_lt_zero.mpr R.radius_pos) R.radius_pos)]
      with p hp ht
    exact ⟨(R.smooth _ hp _ ht).comp p (by unfold i; fun_prop), R.initial_value _ hp, R.hasDerivAt _ hp _ ht⟩
  refine ⟨G, ?_⟩
  have hG := hev.self_of_nhds.1.continuousAt.tendsto
  rw [hev.self_of_nhds.2.1] at hG
  filter_upwards [hev, hG.eventually eq] with p hp he
  exact ⟨hp.1, hp.2.1, he ▸ hp.2.2⟩

omit [FiniteDimensional ℝ E] in
/-- Uniqueness on germs for autonomous locally smooth equations. -/
public theorem germ_unique {t : ℝ} {f g : ℝ → E} (h : ContDiffAt ℝ 1 V (f t))
    (hf : ∀ᶠ s in 𝓝 t, HasDerivAt f (V (f s)) s)
    (hg : ∀ᶠ s in 𝓝 t, HasDerivAt g (V (g s)) s)
    (hfg : f t = g t) : f =ᶠ[𝓝 t] g := by
  obtain ⟨K, U, hu, hK⟩ := h.exists_lipschitzOnWith
  exact ODE_solution_unique_of_eventually
    (Eventually.of_forall fun _ => hK)
    (hf.and (hf.self_of_nhds.continuousAt.tendsto hu))
    (hg.and (hg.self_of_nhds.continuousAt.tendsto (hfg ▸ hu))) hfg

end Yamabe.Surgery.ProductGeometry.Shear

/-!
## Local Hamiltonian flows preserve area

Elementary Euclidean derivative calculation for autonomous planar flows.
-/

namespace Yamabe.Surgery.ProductGeometry.Shear

noncomputable section
open Filter Set Topology
open scoped ContDiff

public abbrev Plane := ℝ × ℝ

/-- Determinant in momentum-angle order. -/
@[expose] public def det (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

private lemma lin_apply (L : Plane →L[ℝ] ℝ) (v : Plane) :
    L v = v.1 * L (1,0) + v.2 * L (0,1) :=
  calc L v = L (v.1 • (1,0) + v.2 • (0,1)) := by congr; ext <;> simp
       _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Negative area-gradient. -/
@[expose] public def ham (A : Plane → ℝ) (x : Plane) : Plane :=
  (-(fderiv ℝ A x) (0,1), (fderiv ℝ A x) (1,0))

private def sharp : (Plane →L[ℝ] ℝ) →L[ℝ] Plane :=
  (-ContinuousLinearMap.apply ℝ ℝ (0,1)).prod (ContinuousLinearMap.apply ℝ ℝ (1,0))

private lemma det_sharp (L : Plane →L[ℝ] ℝ) (v : Plane) :
    det (sharp L) v = -L v := by
  rw [lin_apply]
  change -(L (0,1)) * v.2 - L (1,0) * v.1 = _
  ring

public lemma det_ham (A : Plane → ℝ) (x v : Plane) :
    det (ham A x) v = -(fderiv ℝ A x) v := det_sharp _ _

variable {A : Plane → ℝ} {x : Plane}

public lemma contDiffAt_ham (h : ContDiffAt ℝ ∞ A x) : ContDiffAt ℝ ∞ (ham A) x :=
  sharp.contDiff.contDiffAt.comp x (h.fderiv_right (by simp))

private lemma second : minSmoothness ℝ 2 ≤ ∞ := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)

private lemma symm (h : ContDiffAt ℝ ∞ A x) (u v : Plane) :
    det (fderiv ℝ (ham A) x u) v = det (fderiv ℝ (ham A) x v) u := by
  have h2 := ((h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h3 : fderiv ℝ (ham A) x = sharp.comp (fderiv ℝ (fderiv ℝ A) x) :=
    (sharp.hasFDerivAt.comp x h2).fderiv
  rw [h3, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, det_sharp, det_sharp,
      h.isSymmSndFDerivAt second]

variable {F : ℝ × Plane → Plane} {t : ℝ}

private lemma hess_time (hA : ContDiffAt ℝ ∞ A (F (t,x)))
    (hf : ContDiffAt ℝ ∞ F (t,x))
    (ht : ∀ᶠ p in 𝓝 (t,x), fderiv ℝ F p (1,0) = ham A (F p))
    (u : ℝ × Plane) :
    HasDerivAt (fun s => fderiv ℝ F (s,x) u)
      (fderiv ℝ (ham A) (F (t,x)) (fderiv ℝ F (t,x) u)) t := by
  have hD (v) := (ContinuousLinearMap.apply ℝ Plane v).hasFDerivAt.comp (t,x)
    ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hV := ((contDiffAt_ham hA).differentiableAt (by simp)).hasFDerivAt.comp (t,x)
    (hf.differentiableAt (by simp)).hasFDerivAt
  have h := (hD (1,0)).unique (hV.congr_of_eventuallyEq ht)
  have hv : fderiv ℝ (fderiv ℝ F) (t,x) u (1,0) =
      fderiv ℝ (ham A) (F (t,x)) (fderiv ℝ F (t,x) u) := DFunLike.congr_fun h u
  rw [← hv, hf.isSymmSndFDerivAt second]
  exact (hD u).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private lemma deriv_det {f g : ℝ → Plane} {u v : Plane}
    (hf : HasDerivAt f u t) (hg : HasDerivAt g v t) :
    HasDerivAt (fun s => det (f s) (g s)) (det u (g t) - det v (f t)) t := by
  have fst {k : ℝ → Plane} {w} (h : HasDerivAt k w t) : HasDerivAt (fun s => (k s).1) w.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  have snd {k : ℝ → Plane} {w} (h : HasDerivAt k w t) : HasDerivAt (fun s => (k s).2) w.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  convert ((fst hf).mul (snd hg)).sub ((snd hf).mul (fst hg)) using 1 <;> try rfl
  unfold det
  ring

/-- Fill in the short segment in the time variable when working in germs. -/
public lemma ev_segment {X : Type*} [TopologicalSpace X] {P : ℝ × X → Prop} {y : X}
    (h : ∀ᶠ z in 𝓝 (0,y), P z) :
    ∀ᶠ z in 𝓝 (0,y), ∀ s ∈ uIcc 0 z.1, P (s, z.2) := by
  obtain ⟨u, hu, v, hv, he⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨a,b,hab,he'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds hab.1 hab.2) hv] with z hz s hs
  exact he ⟨he' (ordConnected_Ioo.uIcc_subset hab hz.1 hs), hz.2⟩

private lemma const_of_deriv {f : ℝ → ℝ} (h : ∀ s ∈ uIcc 0 t, HasDerivAt f 0 s) :
    f t = f 0 := by
  have := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (h s hs).hasDerivWithinAt) (fun _ _ => norm_zero.le)
    left_mem_uIcc right_mem_uIcc
  simpa [sub_eq_zero] using this

private lemma initial (hf : ContDiffAt ℝ ∞ F (0,x)) (hz : ∀ᶠ y in 𝓝 x, F (0,y) = y)
    (ht : fderiv ℝ F (0,x) (1,0) = ham A (F (0,x))) (u : ℝ × Plane) :
    fderiv ℝ F (0,x) u = u.1 • ham A x + u.2 := by
  have hspace : fderiv ℝ F (0,x) (0,u.2) = u.2 := DFunLike.congr_fun
    (((hf.differentiableAt (by simp)).hasFDerivAt.comp x
      (ContinuousLinearMap.inr ℝ ℝ Plane).hasFDerivAt).unique
      ((hasFDerivAt_id x).congr_of_eventuallyEq hz)) u.2
  conv => lhs; arg 2; rw [show u = u.1 • (1,0) + (0,u.2) by ext <;> simp]
  rw [map_add, map_smul, ht, hz.self_of_nhds, hspace]

private lemma det_initial (u v : ℝ × Plane) :
    det (u.1 • ham A x + u.2) (v.1 • ham A x + v.2) =
      det u.2 v.2 - (u.1 * fderiv ℝ A x v.2 - v.1 * fderiv ℝ A x u.2) := by
  rw [← neg_eq_iff_eq_neg.mpr (det_ham A x v.2),
      ← neg_eq_iff_eq_neg.mpr (det_ham A x u.2)]
  simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Conservation laws for the local planar Hamiltonian flow.
The determinant identity is stated on extended phase space (includes time). -/
public theorem conservation (hA : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ A y)
    (h : ∀ᶠ p in 𝓝 (0,x),
      ContDiffAt ℝ ∞ F p ∧ F (0,p.2) = p.2 ∧
      HasDerivAt (fun t => F (t,p.2)) (ham A (F p)) p.1) :
    ∀ᶠ p in 𝓝 (0,x), A (F p) = A p.2 ∧
      ∀ u v, det (fderiv ℝ F p u) (fderiv ℝ F p v) =
        det u.2 v.2 - (u.1 * fderiv ℝ A p.2 v.2 - v.1 * fderiv ℝ A p.2 u.2) := by
  have h0 := h.self_of_nhds
  have hf0 : Tendsto F (𝓝 (0,x)) (𝓝 x) :=
    by simpa only [h0.2.1] using h0.1.continuousAt.tendsto
  have hz : ∀ᶠ y in 𝓝 x, F (0,y) = y :=
    ((continuousAt_const.prodMk_nhds continuousAt_id).eventually h).mono fun _ hp => hp.2.1
  have ht : ∀ᶠ p in 𝓝 (0,x), fderiv ℝ F p (1,0) = ham A (F p) :=
    h.mono fun p hp => ((hp.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).unique hp.2.2
  filter_upwards [ev_segment (h.and ((hf0.eventually hA).and ht.eventually_nhds)),
    continuousAt_snd.eventually hz.eventually_nhds] with ⟨t,y⟩ H hz'
  constructor
  · have hc := const_of_deriv (t := t) (f := fun s => A (F (s,y))) fun s hs => by
      obtain ⟨⟨-, -, hd⟩, hA', -⟩ := H s hs
      have hzero : fderiv ℝ A (F (s,y)) (ham A (F (s,y))) = 0 := by
        rw [← neg_eq_zero, ← det_ham]
        unfold det
        ring
      rw [← hzero]
      exact (hA'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hd
    exact hc.trans (congrArg A hz'.self_of_nhds)
  intro u v
  have hc := const_of_deriv (t := t)
    (f := fun s => det (fderiv ℝ F (s,y) u) (fderiv ℝ F (s,y) v)) fun s hs => by
      obtain ⟨⟨hf, -⟩, hA', ht'⟩ := H s hs
      have hd := deriv_det (hess_time hA' hf ht' u) (hess_time hA' hf ht' v)
      rwa [symm hA', sub_self] at hd
  obtain ⟨⟨hf, -⟩, -, ht'⟩ := H 0 left_mem_uIcc
  have hi := initial hf hz' ht'.self_of_nhds
  rw [hc, hi, hi]
  exact det_initial u v

end
end Yamabe.Surgery.ProductGeometry.Shear

end OAI
