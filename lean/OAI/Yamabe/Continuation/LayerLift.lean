module

public import OAI.Yamabe.Continuation.RegularLayers
import OAI.Yamabe.Continuation.ForcingStages
import OAI.Yamabe.Gauge.Slice
import OAI.Yamabe.Gauge.OrbitSpace
import OAI.Yamabe.Manifolds.Space.Local
import OAI.Yamabe.Continuation.StableLift
import OAI.Yamabe.Continuation.LinearStabilization

namespace OAI

/-!
# Stabilizing a layer of equations

Apply the lifting lemma to the product of the parameter and configuration
spaces. Gauge slices supply local sections and Fredholm augmentation gives
the derivative splitting.
-/

noncomputable section

namespace Yamabe.Continuation.EquationLayer.RegularEquation

open Set Filter Topology

open StratumInduction.Lifting
open scoped ContDiff

section

variable {I : Type} {l : EquationLayer I} (h : l.RegularEquation) (s : ParameterStage I)

private def probes (l : EquationLayer I) (s : ParameterStage I) (i : I)
    (z : s.parameters × l.X) : l.Y := l.probe i (s.time z.1) z.2

private def stabilized (l : EquationLayer I) (s : ParameterStage I) {J : Type} [Fintype J] (j : J → I)
    (z : (s.parameters × l.X) × (J → ℝ)) : l.Y :=
  l.eval s z.1.1 z.1.2 + ∑ i, z.2 i • probes l s (j i) z.1

include h

private theorem probes_smooth (i : I) : ContDiff ℝ ∞ (probes l s i) :=
  (h.probe_smooth i).comp ((s.time.contDiff.comp contDiff_fst).prodMk contDiff_snd)

private theorem local_gauge (x : l.X) (hx : x ∈ l.U) :
    ∃ g : l.a.OrbitSpace → l.X, g (l.a.orbitProjection x) = x ∧
      ∀ᶠ q in 𝓝 (l.a.orbitProjection x), ContinuousAt g q ∧ l.a.orbitProjection (g q) = q := by
  obtain ⟨B, ⟨t⟩⟩ := (h.fredholmEquation 0).aGood.has_slice (h.free x hx)
  choose rep hrep using l.a.surjective_q
  let g := t.proj ∘ rep
  have hg (y) (hy : y ∈ t.U) : g (l.a.orbitProjection y) = t.proj y := by
    obtain ⟨a, ha⟩ := l.a.q_eq_q.mp (hrep (l.a.orbitProjection y)).symm
    exact (congrArg t.proj ha.symm).trans (t.proj_act a hy)
  refine ⟨g, (hg x t.mem).trans t.proj_self, ?_⟩
  filter_upwards [(l.a.isOpenMap_q _ t.isOpen).mem_nhds (mem_image_of_mem _ t.mem)]
  rintro _ ⟨y, hy, rfl⟩
  rw [hg y hy, t.q_proj]
  refine ⟨?_, rfl⟩
  have hn := t.isOpen.mem_nhds hy
  have hc : ContinuousAt (g ∘ l.a.orbitProjection) y :=
    (t.smoothOn_proj.smoothAt hn).continuousAt.congr
      ((eventually_mem_set.mpr hn).mono fun z hz => (hg z hz).symm)
  exact (tendsto_map'_iff.mpr hc.tendsto).mono_left (l.a.isOpenMap_q.nhds_le y)

private theorem stabilize_layer (z : s.parameters × l.X) (_ : z.2 ∈ l.U)
    (hd : Dense (Submodule.span ℝ (range fun i => probes l s i z) : Set l.Y))
    (K : s.parameters × l.X →L[ℝ] l.Y) (hK : IsCompactOperator K) :
    ∃ (J : Type) (_ : Fintype J) (is : J → I)
      (R : l.Y →L[ℝ] s.parameters × l.X) (b : J → l.Y →L[ℝ] ℝ),
      ∀ y, fderiv ℝ (Function.uncurry (l.eval s)) z (R y) + K (R y) +
        ∑ j, b j y • probes l s (is j) z = y := by
  obtain ⟨B, -, hL⟩ := ((h.eval_global s z.1).fredholm z.2).exists_fredholm_augmentation
  refine stabilize_augmented _ (.inr ..) _ hL (.fst ..) (.inl ..)
    (fun _ => rfl) ?_ _ hd K hK
  exact fun x => DFunLike.congr_fun
    (partial_right _ z.1 z.2 ((h.eval_smooth s).differentiable (by simp) z)) x

private theorem lift_raw (K : Set (s.parameters × l.Configuration)) (hK : IsCompact K) :
    ∃ (J : Type) (_ : Fintype J) (j : J → I) (d : C(K, (s.parameters × l.a.OrbitSpace) × (J → ℝ))),
    ∀ k : K,
      (∃ x ∈ l.U, l.a.orbitProjection x = (d k).1.2 ∧
        stabilized l s j (((d k).1.1, x), (d k).2) = 0 ∧
        SplitSurjective (fderiv ℝ (stabilized l s j) (((d k).1.1, x), (d k).2))) ∧
      (l.Solution s k.val.1 k.val.2 → d k = ((k.val.1, k.val.2.val), 0)) := by
  obtain ⟨R, rA, rM, rC, a, D, dense, times, span⟩ := h.span
  let P : LiftProblem I (s.parameters × l.X) l.Y R (s.parameters × l.a.OrbitSpace) := {
    U := Prod.snd ⁻¹' l.U
    proj := fun z => (z.1, l.a.orbitProjection z.2)
    f := Function.uncurry (l.eval s)
    p := probes l s
    a := a
    D := D
    open_domain := h.openU.preimage continuous_snd
    continuous_projection := continuous_fst.prodMk (l.a.continuous_q.comp continuous_snd)
    lifts := by
      rintro ⟨p, x⟩ hx
      obtain ⟨g, hgx, hg⟩ := local_gauge h x hx
      refine ⟨fun z => (z.1, g z.2), Prod.ext rfl hgx, ?_⟩
      filter_upwards [(continuous_snd.tendsto (p, l.a.orbitProjection x)).eventually hg] with z hz
      exact ⟨continuousAt_fst.prodMk (hz.1.comp continuousAt_snd), Prod.ext rfl hz.2⟩
    regular := (h.eval_smooth s).of_le (by simp)
    regP i := (probes_smooth h s i).of_le (by simp)
    compactP i z := compact_partial _ z.1 z.2
      ((probes_smooth h s i).differentiable (by simp) z)
      (h.probe_compact i (s.time z.1) z.2)
    moves := by
      rintro ⟨p, x⟩ ⟨p', y⟩ he
      obtain ⟨rfl, he⟩ := Prod.mk.inj he
      obtain ⟨g, rfl⟩ := l.a.q_eq_q.mp he
      exact ⟨(l.b.lin g).toContinuousLinearMap, (h.eval_equivariant s p g x).symm,
        fun i => (h.probe_equivariant i _ g x).symm⟩
    dense := dense
    times i r hr := by
      obtain ⟨j, hj⟩ := times i r hr
      exact ⟨j, fun z hz => hj _ _ hz⟩
    span z hz := span _ _ hz
    stabilize := stabilize_layer h s
  }
  have := (h.fredholmEquation 0).aGood.metrizableSpace
  have := isCompact_iff_compactSpace.mp hK
  let e : C(K, s.parameters × l.a.OrbitSpace) :=
    ⟨fun k => (k.val.1, k.val.2.val),
     continuous_subtype_val.fst.prodMk (continuous_subtype_val.comp continuous_subtype_val.snd)⟩
  have he (k : K) : e k ∈ P.proj '' P.U := by
    obtain ⟨x, hx, hxk⟩ := k.val.2.property
    exact ⟨(k.val.1, x), hx, Prod.ext rfl hxk⟩
  obtain ⟨J, hJ, j, d, hd⟩ := P.lift e he
  refine ⟨J, hJ, j, d, fun k => ⟨?_, ?_⟩⟩
  · obtain ⟨⟨p, x⟩, hx, hxk, hf, hs⟩ := (hd k).1
    obtain rfl : p = (d k).1.1 := congrArg Prod.fst hxk
    exact ⟨x, hx, congrArg Prod.snd hxk, hf, hs⟩
  · rintro ⟨x, hx, hxk, hf⟩
    exact (hd k).2 ⟨(k.val.1, x), hx, Prod.ext rfl hxk, hf⟩
end

public theorem lift_regular_solution {I : Type} {l : EquationLayer I} (h : l.RegularEquation)
    (s : ParameterStage I) (K : Set (s.parameters × l.Configuration)) (hK : IsCompact K) :
    ∃ (J : Type) (_ : Fintype J) (j : J → I) (g : K → l.RegularSolution (s.extend j)),
      Continuous g ∧ ∀ x : K, l.Solution s x.val.1 x.val.2 →
        (g x).val = ((x.val.1, 0), x.val.2) := by
  obtain ⟨J, hJ, j, d, hd⟩ := lift_raw h s K hK
  let t := s.extend j
  let param (k : K) : t.parameters := ((d k).1.1, (d k).2)
  let q (k : K) : l.Configuration := ⟨(d k).1.2, by
    obtain ⟨x, hx, hxk, -⟩ := (hd k).1
    exact ⟨x, hx, hxk⟩⟩
  have ok (k : K) : l.Solution t (param k) (q k) ∧ l.Regular t (param k) (q k) := by
    obtain ⟨x, hx, hxk, h0, ⟨R, hR⟩⟩ := (hd k).1
    let f (z : (s.parameters × l.X) × (J → ℝ)) : t.parameters × l.X := ((z.1.1, z.2), z.1.2)
    have e : Function.uncurry (l.eval t) ∘ f = stabilized l s j :=
      funext fun z => l.eval_extend s j _ _ _
    let z := (((d k).1.1, x), (d k).2)
    refine ⟨⟨x, hx, hxk, (congrFun e z).trans h0⟩, x, hx, hxk, ?_⟩
    apply h.surjective_eval_of_comp t z f
    · exact (differentiable_fst.fst.prodMk differentiable_snd).prodMk differentiable_fst.snd
    · rw [e]
      exact fun y => ⟨R y, hR y⟩
  have hp : Continuous param := d.continuous.fst.fst.prodMk d.continuous.snd
  have hq : Continuous q := d.continuous.fst.snd.subtype_mk _
  refine ⟨J, hJ, j, fun k => ⟨(param k, q k), ok k⟩, (hp.prodMk hq).subtype_mk _, ?_⟩
  intro k hk
  refine Prod.ext ?_ (Subtype.ext (congrArg (Prod.snd ∘ Prod.fst) ((hd k).2 hk)))
  change ((d k).1.1, (d k).2) = _
  rw [(hd k).2 hk]

end Yamabe.Continuation.EquationLayer.RegularEquation

end
end OAI

namespace OAI

/-!
# Stable lifting in one layer

The stabilized family admits a continuous lift preserving the prescribed data.
-/

public section
noncomputable section

namespace Yamabe.Continuation.EquationLayer.RegularEquation

/-- Fill a compact family in parameter × configuration space by regular
solutions after extending the stage; agree by inclusion on solutions. -/
theorem liftReg {I : Type} {l : EquationLayer I} (h : l.RegularEquation)
    (s : ParameterStage I) (K : Set (s.parameters × l.Configuration)) (hK : IsCompact K) :
    ∃ (J : Type) (_ : Fintype J) (j : J → I) (g : K → l.RegularSolution (s.extend j)),
      Continuous g ∧ ∀ x : K, l.Solution s x.val.1 x.val.2 →
        (g x).val = ((x.val.1, 0), x.val.2) :=
  (lift_regular_solution h s K hK)

end Yamabe.Continuation.EquationLayer.RegularEquation

end

end

end OAI
