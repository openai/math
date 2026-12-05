module

public import OAI.Yamabe.Manifolds.Parametric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace OAI

/-!
# Higher spatial derivatives of parameterized maps
-/

open Filter
open scoped Topology

public section

namespace Yamabe.Manifolds

variable {P E F : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : P → E → F} {n : ℕ∞} {p : P} {x : E}

theorem Parametric.of_zero (h : ∀ᶠ y in 𝓝 (p, x),
    ContinuousAt (fun z : P × E => f z.1 z.2) y) :
    Parametric 0 f p x := by
  filter_upwards [h.eventually_nhds] with y hy
  constructor
  · rw [WithTop.coe_zero, contDiffAt_zero]
    have hu : ∀ᶠ t in 𝓝 y.2, ContinuousAt (f y.1) t := by
      filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hy] with t ht
      exact ht.comp (f := fun t => (y.1, t)) (continuousAt_const.prodMk continuousAt_id)
    exact ⟨_, hu, fun _ ht => ContinuousAt.continuousWithinAt ht⟩
  · intro k hk
    simp at hk
    subst k
    simp_rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.continuousAt.comp
      hy.self_of_nhds

theorem parametric_zero_iff :
    Parametric 0 f p x ↔ ∀ᶠ y in 𝓝 (p, x),
      ContinuousAt (fun z : P × E => f z.1 z.2) y :=
  ⟨fun h => h.eventually.mono fun _ hy => hy.continuousAt, Parametric.of_zero⟩

theorem parametric_succ_iff :
    Parametric (n + 1) f p x ↔ Parametric n (fun q => fderiv ℝ (f q)) p x ∧
      (∀ᶠ y in 𝓝 (p, x), DifferentiableAt ℝ (f y.1) y.2 ∧
        ContinuousAt (fun z : P × E => f z.1 z.2) y) := by
  constructor
  · intro hf
    refine ⟨hf.fderiv le_rfl, ?_⟩
    filter_upwards [hf.eventually] with _ hy
    exact ⟨hy.contDiffAt.differentiableAt (by simp), hy.continuousAt⟩
  · rintro ⟨hdf, hf⟩
    have h0 := Parametric.of_zero (hf.mono fun _ hy => hy.2)
    filter_upwards [hdf.eventually, hf.eventually_nhds, h0.eventually] with y hdy hy h0y
    constructor
    · have hnat (k : ℕ) (hk : ↑k ≤ n) :
          ContDiffAt ℝ (k + 1) (f y.1) y.2 := by
        rw [contDiffAt_succ_iff_hasFDerivAt]
        refine ⟨fderiv ℝ (f y.1), ?_, hdy.contDiffAt.of_le (by exact_mod_cast hk)⟩
        have hz : ∀ᶠ t in 𝓝 y.2, DifferentiableAt ℝ (f y.1) t :=
          (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hy.mono fun _ hz => hz.1)
        exact ⟨_, hz, fun _ ht => DifferentiableAt.hasFDerivAt ht⟩
      cases n
      · exact contDiffAt_infty.mpr fun k => (hnat k le_top).of_le (by simp)
      · exact hnat _ le_rfl
    · rintro (_ | k) hk
      · exact h0y.continuousAt_iteratedFDeriv le_rfl
      · have hk' : ↑k ≤ n := by
          push_cast at hk
          exact (ENat.add_le_add_iff_right (by simp)).mp hk
        simp_rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
        exact (continuousMultilinearCurryRightEquiv' ℝ k E F).symm.continuous.continuousAt.comp
          (hdy.continuousAt_iteratedFDeriv hk')

theorem Parametric.of_succ {g : P → E → E →L[ℝ] F} (hg : Parametric n g p x)
    (h : ∀ᶠ y in 𝓝 (p, x), HasFDerivAt (f y.1) (g y.1 y.2) y.2 ∧
      ContinuousAt (fun z : P × E => f z.1 z.2) y) :
    Parametric (n + 1) f p x :=
  parametric_succ_iff.mpr
    ⟨hg.congr (h.mono fun _ hy => hy.1.fderiv.symm),
     h.mono fun _ hy => ⟨hy.1.differentiableAt, hy.2⟩⟩

theorem Parametric.post {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hf : Parametric n f p x) {g : F → G} (hg : ContDiff ℝ n g) :
    Parametric n (fun q => g ∘ f q) p x :=
  (Parametric.of_contDiff hg).comp hf

theorem Parametric.iterated {m : ℕ} {k : ℕ∞} (hf : Parametric n f p x) (hm : k + m ≤ n) :
    Parametric k (fun q => iteratedFDeriv ℝ m (f q)) p x := by
  induction m generalizing k with
  | zero =>
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact (Parametric.of_contDiff (continuousMultilinearCurryFin0 ℝ E F).symm.contDiff).comp
      (hf.mono (by simpa using hm))
  | succ m ih =>
    simp_rw [iteratedFDeriv_succ_eq_comp_left]
    have hm' : (k + 1) + m ≤ n := by
      rw [add_assoc, add_comm 1]
      exact_mod_cast hm
    have hc := LinearIsometryEquiv.contDiff
      (E := E →L[ℝ] E [×m]→L[ℝ] F)
      (F := E [×(m + 1)]→L[ℝ] F) (𝕜 := ℝ) (n := ↑k)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F).symm
    exact ((ih hm').fderiv le_rfl).post hc

end Yamabe.Manifolds

end

end OAI
