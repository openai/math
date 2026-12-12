module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.AlgebraicGraphs
public import OAI.Analysis.Nash.Theory
public import OAI.Analysis.Nash.AlgebraicClosure
public import Mathlib.Analysis.Analytic.Constructions
import OAI.NumberTheory.Transcendence.Fields.CountableImages
import OAI.NumberTheory.Transcendence.Shared.DenseNF
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Connected.Clopen

/-!
# Algebraic functions on connected analytic graphs

Analytic functions algebraic over the parameter coordinates satisfy an
identity principle on a connected graph. At an algebraically independent
parameter, equality of their evaluations detects global equality. Two
such evaluations are related by a complex field automorphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Filter Topology OAI.Analysis.Nash

open Fields IntermediateField
variable {ι μ : Type} [Fintype ι] [Fintype μ] {idx : μ → ι} {Z : Set (ι → ℂ)}
variable {x y : ι → ℂ}

omit [Fintype ι] [Fintype μ] in
private lemma continuous_selectCoordinates (idx : μ → ι) : Continuous (fun z : ι → ℂ => z ∘ idx) :=
  continuous_pi fun _ => continuous_apply _

namespace IsConnectedAlgebraicGraph

variable (h : IsConnectedAlgebraicGraph idx Z)
include h

/-- Identity theorem on the graph. -/
lemma eq_zero_of_eventuallyEq {g : (ι → ℂ) → ℂ} (an : AnalyticOnNhd ℂ g Z)
    (hx : x ∈ Z) (hg : g =ᶠ[𝓝[Z] x] 0) (hy : y ∈ Z) : g y = 0 := by
  let P z := g =ᶠ[𝓝[Z] z] 0
  suffices P x ↔ P y from (this.mp hg).self_of_nhdsWithin hy
  refine h.connected.isPreconnected.induction₂ (fun z w => P z ↔ P w) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hy
  intro z hz
  by_cases hp : P z
  · have hp' := eventually_nhdsWithin_iff.mp hp
    filter_upwards [hp'.eventually_nhds.filter_mono nhdsWithin_le_nhds] with w hw
    exact iff_of_true hp (eventually_nhdsWithin_iff.mpr hw)
  · -- Continue through a ball in the local chart.
    obtain ⟨f,af,fw,bw⟩ := h.loc z hz
    obtain ⟨r,hr,ball⟩ := Metric.eventually_nhds_iff.mp (af.eventually_analyticAt.and fw)
    have near := ((continuous_selectCoordinates idx).tendsto z).mono_left (nhdsWithin_le_nhds (s := Z))
    filter_upwards [bw, near.eventually (Metric.ball_mem_nhds _ hr)] with w ew mw
    refine iff_of_false hp (fun pw => hp ?_)
    have tf : Tendsto f (𝓝 (w ∘ idx)) (𝓝[Z] w) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(ball mw).1.continuousAt.tendsto.trans_eq (congrArg _ ew),
          (Metric.isOpen_ball.eventually_mem mw).mono (fun _ mv => (ball mv).2.1)⟩
    have on : AnalyticOnNhd ℂ (g ∘ f) (Metric.ball (z ∘ idx) r) :=
      fun v mv => (an _ (ball mv).2.1).comp (ball mv).1
    have zero := on.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected mw (tf.eventually pw)
    filter_upwards [bw, near.eventually (Metric.ball_mem_nhds _ hr)] with v ev mv
    rw [← ev]
    exact zero mv

/-- Test vanishing along any continuous section germ. -/
lemma eq_zero_of_section (g : (ι → ℂ) → ℂ) (an : AnalyticOnNhd ℂ g Z)
    {c : μ → ℂ} {f : (μ → ℂ) → ι → ℂ} (co : ContinuousAt f c)
    (event : ∀ᶠ t in 𝓝 c, f t ∈ Z ∧ f t ∘ idx = t ∧ g (f t) = 0) :
    ∀ b ∈ Z, g b = 0 := by
  obtain ⟨hc,qc,_⟩ := event.self_of_nhds
  have tf : Tendsto f (𝓝 c) (𝓝[Z] (f c)) :=
    tendsto_nhdsWithin_iff.mpr ⟨co,event.mono fun _ h => h.1⟩
  have nt : Tendsto (fun z => z ∘ idx) (𝓝[Z] (f c)) (𝓝 c) :=
    (((continuous_selectCoordinates idx).tendsto (f c)).mono_left nhdsWithin_le_nhds).trans_eq
      (congrArg _ qc)
  obtain ⟨w,_,_,bw⟩ := h.loc _ hc
  intro b hb
  refine h.eq_zero_of_eventuallyEq an hc ?_ hb
  filter_upwards [bw, nt.eventually (tf.eventually bw), nt.eventually event] with z hz ez gz
  change w (f (z ∘ idx) ∘ idx) = _ at ez
  rw [gz.2.1, hz] at ez
  rw [ez]
  exact gz.2.2

lemma aclQ_le_selected (hx : x ∈ Z) : aclQ x ≤ aclQ (x ∘ idx) :=
  acl_le_acl.mpr (adjoin_le_iff.mpr (Set.range_subset_iff.mpr (h.alg x hx)))

/-- Density of algebraic tuples in Z. -/
lemma frequently_algebraic (hx : x ∈ Z) :
    ∃ᶠ z in 𝓝 x, z ∈ Z ∧ ∀ i, IsAlgebraic ℚ (z i) := by
  obtain ⟨f,af,fw,bw⟩ := h.loc x hx
  have fx := bw.self_of_nhdsWithin hx
  have tf : Tendsto f (𝓝 (x ∘ idx)) (𝓝 x) := af.continuousAt.tendsto.trans_eq (congrArg _ fx)
  apply tf.frequently
  have d : Dense ((⊥ : IntermediateField ℚ ℂ).acl : Set ℂ) := by
    rw [acl_bot]
    exact dense_of_I_mem (Complex.isIntegral_I ℚ)
  have s := mem_closure_iff_frequently.mp
    ((dense_pi Set.univ (fun _ _ => d)) (x ∘ idx))
  refine (s.and_eventually fw).mono ?_
  rintro z ⟨hz,hz',ez⟩
  have a : aclQ (f z ∘ idx) ≤ (⊥ : IntermediateField ℚ ℂ).acl := by
    rw [ez]
    exact acl_le_acl.mpr (adjoin_le_iff.mpr (Set.range_subset_iff.mpr (fun i => hz i trivial)))
  rw [acl_bot] at a
  exact ⟨hz',fun i => mem_algebraicClosure_iff.mp (a (h.alg _ hz' i))⟩

end IsConnectedAlgebraicGraph

/-- Functions analytic near the graph and algebraic over its point coordinates.
They jointly admit connecting automorphisms.
-/
def algebraicFunctionRing (Z : Set (ι → ℂ)) : Subring ((ι → ℂ) → ℂ) where
  carrier := {g | AnalyticOnNhd ℂ g Z ∧ ∀ z ∈ Z, g z ∈ aclQ z}
  zero_mem' := ⟨analyticOnNhd_const,fun _ _ => zero_mem _⟩
  one_mem' := ⟨analyticOnNhd_const,fun _ _ => one_mem _⟩
  add_mem' hf hg := ⟨hf.1.add hg.1,fun z hz => add_mem (hf.2 z hz) (hg.2 z hz)⟩
  mul_mem' hf hg := ⟨hf.1.mul hg.1,fun z hz => mul_mem (hf.2 z hz) (hg.2 z hz)⟩
  neg_mem' hf := ⟨hf.1.neg,fun z hz => neg_mem (hf.2 z hz)⟩

def coordinateFunction (Z : Set (ι → ℂ)) (i : ι) : algebraicFunctionRing Z :=
  ⟨fun z => z i,fun _ _ => (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt _,
    fun _ _ => le_acl _ (subset_adjoin _ _ (Set.mem_range_self _))⟩

namespace IsConnectedAlgebraicGraph

variable (h : IsConnectedAlgebraicGraph idx Z) [NashTheory]
include h

/-- Test vanishing at a single generic point. -/
lemma eval_eq_zero_iff (hx : x ∈ Z) (hai : AlgebraicIndependent ℚ (x ∘ idx))
    (g : algebraicFunctionRing Z) :
    g.val x = 0 ↔ ∀ z ∈ Z, g.val z = 0 := by
  refine ⟨fun hg => ?_,fun hg => hg _ hx⟩
  obtain ⟨f,af,fw,bw⟩ := h.loc x hx
  have e := bw.self_of_nhdsWithin hx
  have nash : NashAt (x ∘ idx) (g.val ∘ f) := by
    refine nashAt_of_mem_aclQ ((g.property.1 _ hx).comp_of_eq af e) ?_
    filter_upwards [fw] with t ht
    have r := h.aclQ_le_selected ht.1 (g.property.2 _ ht.1)
    rw [ht.2] at r
    exact r
  have n0 : NashAt (x ∘ idx) (fun _ => (0 : ℂ)) :=
    nashAt_of_mem_aclQ analyticAt_const (Eventually.of_forall fun _ => zero_mem _)
  refine h.eq_zero_of_section _ g.property.1 af.continuousAt ?_
  filter_upwards [fw,nash.eventuallyEq_of_eq n0 hai ((congrArg _ e).trans hg)] with t ht hz
  exact ⟨ht.1,ht.2,hz⟩

private def readout (Z : Set (ι → ℂ)) (x : ι → ℂ) : algebraicFunctionRing Z →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) x).comp (algebraicFunctionRing Z).subtype

/-- Conjugacy to other generic readouts. -/
lemma exists_conjugating_hom (hx : x ∈ Z) (hai : AlgebraicIndependent ℚ (x ∘ idx))
    (F : algebraicFunctionRing Z →+* ℂ)
    (hf : ∀ g, F g = 0 ↔ ∀ z ∈ Z, g.val z = 0) :
    ∃ σ : ℂ ≃+* ℂ, ∀ g : algebraicFunctionRing Z, σ (g.val x) = F g := by
  refine conjugate_of_countable (readout Z x) F ?_
    (fun g => (h.eval_eq_zero_iff hx hai g).trans (hf g).symm)
  exact (Set.countable_coe_iff.mp (countable_aclQ x)).mono (Set.range_subset_iff.mpr fun g => g.property.2 x hx)

/-- One field automorphism moves all functions in the graph ring from
one generic point of the graph to another. -/
lemma exists_conjugating_aut (hx : x ∈ Z) (hy : y ∈ Z)
    (hxa : AlgebraicIndependent ℚ (x ∘ idx))
    (hya : AlgebraicIndependent ℚ (y ∘ idx)) :
    ∃ σ : ℂ ≃+* ℂ, σ ∘ x = y ∧
      ∀ f : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ f Z →
      (∀ z ∈ Z, f z ∈ aclQ z) → σ (f x) = f y := by
  obtain ⟨σ,e⟩ := h.exists_conjugating_hom hx hxa (readout Z y) (h.eval_eq_zero_iff hy hya)
  exact ⟨σ,funext (fun i => e (coordinateFunction Z i)),fun f hf ha => e ⟨f,hf,ha⟩⟩

end IsConnectedAlgebraicGraph
end OAI.NumberTheory.Transcendence.IteratedPeriods
