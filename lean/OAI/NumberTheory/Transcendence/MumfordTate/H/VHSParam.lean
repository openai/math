module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSSliceSpec
public import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Parameter domains: connectedness etc.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem isConnected_of_mem_codiscrete {S : Set ℂ} (h : S ∈ codiscrete ℂ) :
    IsConnected S := by
  rw [← compl_compl S]
  have hl : IsLindelof Sᶜ := isLindelof_iff_lindelofSpace.mpr inferInstance
  have hc := hl.countable_of_isDiscrete (mem_codiscrete'.mp h).2
  exact hc.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)

theorem isPreconnected_of_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {U : Set X}
    (h : ∀ x ∈ U, ∃ f : X → ℂ, (∀ z, AnalyticAt ℂ f z) ∧ f x ≠ 0 ∧
      ∀ y, f y ≠ 0 → y ∈ U) :
    IsPreconnected U := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  let l (t : ℂ) := x + t • (y - x)
  have h0 : l 0 = x := by simp [l]
  have h1 : l 1 = y := by simp [l]
  refine ⟨l '' (l ⁻¹' U), Set.image_preimage_subset ..,
    ⟨0, show l 0 ∈ U from h0.symm ▸ hx, h0⟩,
    ⟨1, show l 1 ∈ U from h1.symm ▸ hy, h1⟩,
    .image (isConnected_of_mem_codiscrete ?_).isPreconnected _ (by unfold l; fun_prop)⟩
  obtain ⟨f, ha, hx, hsub⟩ := h x hx
  have H : AnalyticOnNhd ℂ (f ∘ l) Set.univ :=
    fun t _ => (ha _).comp (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  rcases H.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with H | H
  · exact (hx (by simpa [h0] using H (Set.mem_univ 0))).elim
  · exact H.mono (fun _ ht => hsub _ ht)

variable {U : Set E}

theorem ParamOpen.analytic (h : ParamOpen U) (x) (hx : x ∈ U) :
    ∃ f : E → ℂ, (∀ z, AnalyticAt ℂ f z) ∧ f x ≠ 0 ∧ ∀ y, f y ≠ 0 → y ∈ U := by
  obtain ⟨ι, b, _, hb⟩ := h
  obtain ⟨p, hx, hp⟩ := hb x hx
  exact ⟨fun y => p.eval (b y),
    fun _ => AnalyticOnNhd.eval_linearMap b.toLinearMap p _ (Set.mem_univ _), hx, hp⟩

theorem ParamOpen.isOpen (h : ParamOpen U) : IsOpen U := by
  refine isOpen_iff_mem_nhds.mpr (fun x hx => ?_)
  obtain ⟨f, ha, hx, hf⟩ := h.analytic _ hx
  exact ((ha x).continuousAt.eventually_ne hx).mono hf

theorem ParamOpen.isPreconnected (h : ParamOpen U) : IsPreconnected U :=
  isPreconnected_of_analytic h.analytic

omit [FiniteDimensional ℂ E] in
theorem ParamOpen.affine {D : Type}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (h : ParamOpen U) (a : E) (l : D →ₗ[ℂ] E) :
    ParamOpen {x | a + l x ∈ U} := by
  obtain ⟨ι, b, _, hb⟩ := h
  let B := Module.finBasis ℂ D
  let q (i : ι) := MvPolynomial.C (b a i) +
    ∑ j, MvPolynomial.X j * MvPolynomial.C (b (l (B j)) i)
  have hq (x : D) :
      (fun i => MvPolynomial.aeval (B.equivFun x) (q i)) = b (a + l x) := by
    funext i
    have := congrArg (fun v => b (a + l v) i) (B.sum_repr x)
    simpa [-Module.Basis.sum_repr, q, Finset.sum_apply] using this
  refine ⟨_, B.equivFun, inferInstance, fun x hx => ?_⟩
  obtain ⟨p, hx, hp⟩ := hb _ hx
  have eqn (y : D) :
      (MvPolynomial.aeval q p).eval (B.equivFun y) = p.eval (b (a + l y)) := by
    change ((MvPolynomial.aeval (B.equivFun y)).comp (MvPolynomial.aeval q)) p = _
    rw [MvPolynomial.comp_aeval, hq, MvPolynomial.aeval_eq_eval]
  exact ⟨_, by rw [eqn]; exact hx, fun y hy => hp _ (by rw [← eqn]; exact hy)⟩

end OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
