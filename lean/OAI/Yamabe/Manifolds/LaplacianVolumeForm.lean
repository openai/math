module

public import OAI.Yamabe.Manifolds.LaplacianOperators
public import OAI.Yamabe.Manifolds.Riemannian.MetricVolume
public import OAI.Yamabe.Manifolds.Bundle.FormCovariantDerivative
public import OAI.Yamabe.Manifolds.Gram.Trace
import OAI.Yamabe.Manifolds.Orientation.VolumeForm
import OAI.Yamabe.Manifolds.Gram.Gram
import OAI.Yamabe.Manifolds.Bundle.Tensor
import OAI.Yamabe.Manifolds.Bundle.CovariantExterior
import OAI.Yamabe.Manifolds.Alternating.Leibniz
import OAI.Yamabe.Manifolds.Alternating.TopDegree
import OAI.Yamabe.Manifolds.Riemannian.LeviCivita
import OAI.Yamabe.Manifolds.IsGramFrame.ParsevalFrames
import OAI.Yamabe.Manifolds.IsGram.EndomorphismTrace
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative

namespace OAI

/-!
# The divergence as derivative of contraction with volume

Prove that the Levi-Civita connection preserves volume by evaluating
on a local orthonormal frame. Thus the exterior derivative of the
contraction with a vector field is obtained by tracing the covariant
derivative of that field.
-/

public section

open Filter Topology Set Module
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ}

section Algebra
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : Gram E} {b : Fin n → E}

theorem IsGramFrame.alt_update (hb : IsGramFrame g b)
    (α : Alternating E V n) (i : Fin n) (v : E) :
    α (Function.update b i v) = g v (b i) • α b := by
  conv_lhs => rw [← hb.sum_repr' v]
  change α.toAlternatingMap _ = _
  rw [AlternatingMap.map_update_sum, Finset.sum_eq_single i]
  · rw [AlternatingMap.map_update_smul, Function.update_eq_self]
    rfl
  · intro j _ hj
    rw [AlternatingMap.map_update_smul, AlternatingMap.map_update_self _ _ (Ne.symm hj),
      smul_zero]
  · simp

theorem IsGramFrame.alt_ext (hb : IsGramFrame g b) (hn : finrank ℝ E = n)
    {α β : Alternating E V n} (h : α b = β b) : α = β := by
  apply Alternating.ext_basis (hb.basis (by simpa))
  simpa

private theorem contract_remove (α : Alternating E V (n+1)) (b : Fin (n+1) → E)
    (i : Fin (n+1)) (x : E) :
    (-1 : ℝ)^i.val • (Alternating.contract x α) (i.removeNth b) = α (Function.update b i x) := by
  have h := α.toAlternatingMap.map_insertNth i x (i.removeNth b)
  rw [Fin.insertNth_removeNth, ← Int.cast_smul_eq_zsmul ℝ] at h
  push_cast at h
  exact h.symm

theorem Alternating.alternatingUncurry_contract_top [FiniteDimensional ℝ E] (hn : finrank ℝ E = n+1)
    (α : Alternating E V (n+1)) (A : E →L[ℝ] E)
    {f : E →L[ℝ] Alternating E V n} (hf : ∀ v, f v = contract (A v) α) :
    ContinuousAlternatingMap.alternatizeUncurryFin f =
      LinearMap.trace ℝ E A.toLinearMap • α := by
  obtain ⟨g, hg⟩ := exists_isGram E
  obtain ⟨b, hb⟩ : ∃ b : Fin (n+1) → E, IsGramFrame g b := hn ▸ hg.exists_frame
  apply hb.alt_ext hn
  rw [alternatingUncurry_apply, ContinuousAlternatingMap.smul_apply, ← hg.trace_comp, hb.trace,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf, contract_remove, hb.alt_update]
  rfl

theorem IsGramFrame.abs_volForm [FiniteDimensional ℝ E]
    (hb : IsGramFrame g b) (hn : finrank ℝ E = n) (o : Yamabe.Fredholm.LinearOrientation E) :
    |g.volForm o n b| = 1 := by
  have hd : g.density (Density.ofCol b) = 1 := by
    apply Gram.density_of_orthonormal
    rw [Density.col_ofCol]
    exact hb.pair_basis (by simpa)
  simpa only [Density.col_ofCol] using (g.abs_volForm_col o hn _).trans hd

end Algebra

variable {X : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [FiniteDimensional ℝ E] [RegularModel X ⊤]
  {g : Riemannian X} {o : Orientation X} {s : Set X} {x : X}

theorem covariantDerivativeWithin_volForm
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hn : finrank ℝ E = n)
    (hg : g.SmoothMetricWithin 1 s x) (ho : o.RegularWithin s x) :
    ((1 : VectorBundle X ℝ).forms n).covariantDerivativeWithin (VectorConnection.alt (g.leviCivitaWithin s) 0 n)
      (g.volumeForm o n) s x = 0 := by
  subst n
  have hv := Riemannian.SmoothSectionWithin_volumeForm rfl ho hg
  obtain ⟨e, he, hframe⟩ := hg.exists_local_frame
  have hf := hframe.filter_mono (nhdsWithin_mono x (subset_insert x s))
  have hfx := hf.self_of_nhdsWithin hx
  ext u : 1
  apply hfx.alt_ext rfl
  -- Unit norm means the diagonal coefficients of ∇e vanish.
  have hd (i) : g x ((tangentBundle X).covariantDerivativeWithin (g.leviCivitaWithin s) (fun y => e y i) s x u) (e x i) = 0 := by
    have h := hg.diffWithin_pairing hx hs (he i) (he i) u
    have hconst : (fun y => g y (e y i) (e y i)) =ᶠ[𝓝[s] x] fun _ => 1 :=
      hf.mono fun _ hy => hy.diagonal_basis (by simp) i
    rw [diffWithin_congr hx hconst, diffWithin_const, zero_apply,
      hfx.isGram.symm (e x i)] at h
    linarith
  -- Evaluation of the volume on e is locally constant (±1).
  let f := fun y => g.volumeForm o _ y (e y)
  have ha : ∀ᶠ y in 𝓝[s] x, |f y| = 1 :=
    hf.mono fun y hy => hy.abs_volForm rfl (o y)
  have hne : f x ≠ -f x := by
    rcases abs_eq (by norm_num) |>.mp (ha.self_of_nhdsWithin hx) with h|h <;> linarith
  have hc : ContinuousWithinAt f s x :=
    (Bundle.smoothSectionWithin_one.mp (Bundle.SmoothSectionWithin.alternatingTensors_apply hv he)).continuousWithinAt
  have hconst : f =ᶠ[𝓝[s] x] fun _ => f x := by
    filter_upwards [ha, hc.eventually (eventually_ne_nhds hne)] with y hy hne'
    exact (abs_eq_abs.mp (hy.trans (ha.self_of_nhdsWithin hx).symm)).resolve_right hne'
  -- Differentiate the evaluation; every correction term vanishes.
  have h := Bundle.covariantDerivativeWithin_alternatingTensors_apply hx hs (tangentBundle_frame_self x) rfl hv he (g.leviCivitaWithin s) 0 u
  rw [Bundle.one_covariantDerivativeWithin_zero_conn, diffWithin_congr hx hconst, diffWithin_const, zero_apply] at h
  simp only [hfx.alt_update, hd, zero_smul, Finset.sum_const_zero, add_zero] at h
  exact h.symm

theorem covariantDerivative_volForm
    (hn : finrank ℝ E = n)
    (hg : g.SmoothMetricAt 1 x) (ho : o.RegularWithin univ x) :
    ((1 : VectorBundle X ℝ).forms n).covariantDerivative (VectorConnection.alt g.leviCivita 0 n)
      (g.volumeForm o n) x = 0 :=
  covariantDerivativeWithin_volForm uniqueDiffOnLeaves_univ (mem_univ _) hn hg ho

theorem exteriorDerivativeWithin_contract_volForm
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hn : finrank ℝ E = n+1)
    (hg : g.SmoothMetricWithin 1 s x) (ho : o.RegularWithin s x)
    {Y : X → E} (hY : (tangentBundle X).SmoothSectionWithin 1 Y s x) :
    exteriorDerivativeWithin (fun x => Alternating.contract (Y x) (g.volumeForm o (n+1) x)) s x =
      divergenceWithin g Y s x • g.volumeForm o (n+1) x := by
  rw [← Bundle.covariantExteriorWithin_trivial_zero, Bundle.covariantExteriorWithin_eq_alternatize _ (g.leviCivitaWithin s) _ _ _ _ (hg.leviCivitaWithin_symm hx hs)]
  unfold divergenceWithin
  refine Alternating.alternatingUncurry_contract_top hn _ _ fun u => ?_
  rw [Bundle.covariantDerivativeWithin_alternatingTensors_contract hx hs (tangentBundle_frame_self x) rfl hY (Riemannian.SmoothSectionWithin_volumeForm hn ho hg),
    covariantDerivativeWithin_volForm hs hx hn hg ho]
  simp

theorem exteriorDerivative_contract_volForm
    (hn : finrank ℝ E = n+1)
    (hg : g.SmoothMetricAt 1 x) (ho : o.RegularWithin univ x)
    {Y : X → E} (hY : (tangentBundle X).SmoothSectionAt 1 Y x) :
    exteriorDerivative (fun x => Alternating.contract (Y x) (g.volumeForm o (n+1) x)) x =
      divergence g Y x • g.volumeForm o (n+1) x :=
  exteriorDerivativeWithin_contract_volForm uniqueDiffOnLeaves_univ (mem_univ _) hn hg ho hY

end Yamabe.Manifolds

end

end OAI
