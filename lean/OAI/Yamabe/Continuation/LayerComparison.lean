module

public import OAI.Yamabe.Continuation.LiftingProblem
import OAI.Yamabe.Continuation.StabilizationStep
import OAI.Yamabe.Continuation.EndpointComparison
import OAI.Yamabe.Continuation.LayerLift
import OAI.Yamabe.Continuation.StratumInduction
import OAI.Yamabe.Gauge.Slice
import OAI.Yamabe.Gauge.OrbitSpace
import OAI.Yamabe.Cohomology.HomotopyInvariance
import Mathlib.Analysis.Convex.Contractible

namespace OAI

/-!
# Comparison along a path

Stabilize the equations by adding perturbation parameters. The relative lifting
lemma applies on each stratum. Induction then proves the trace vanishing needed
to compare the endpoint counts.
-/

set_option autoImplicit false

namespace Yamabe.Continuation

open Set Filter Topology Metric

section Quotient

open Gauge Manifolds

variable {G E : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : AffineAction G E} {x : E}

variable (ha : a.Regular)
include ha

/-- At a free point, arbitrarily small convex slices map homeomorphically onto
open subsets of the orbit space. -/
private theorem exists_convex_patch (hx : a.Free x) {V : Set E} (hV : V ∈ 𝓝 x) :
    ∃ S : Set E, x ∈ S ∧ S ⊆ V ∧ Convex ℝ S ∧ IsOpenEmbedding (S.domRestrict a.orbitProjection) := by
  obtain ⟨B, ⟨t⟩⟩ := ha.has_slice hx
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hV (inter_mem t.mem_nhds t.eventually_proj))
  let S := ball x r ∩ B ⁻¹' {B x}
  refine ⟨S, ⟨mem_ball_self hr, rfl⟩, fun _ hy => (hsub hy.1).1,
    (convex_ball _ _).inter ((convex_singleton _).linear_preimage B.toLinearMap), ?_⟩
  have hg (y : S) : t.proj y = y :=
    (hsub y.property.1).2.2 ((map_sub B _ _).trans (sub_eq_zero.mpr y.property.2))
  have hu (y : S) : y.val ∈ t.U := (hsub y.property.1).2.1
  refine .of_continuous_injective_isOpenMap (a.continuous_q.comp continuous_subtype_val) ?_ ?_
  · intro y z hy
    obtain ⟨g, he⟩ := a.q_eq_q.mp hy
    exact Subtype.ext <| (hg y).symm.trans <|
      ((t.proj_act g (hu y)).symm.trans (congrArg t.proj he)).trans (hg z)
  intro T hT
  obtain ⟨A, hA, rfl⟩ := isOpen_induced_iff.mp hT
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨y, hy, rfl⟩
  have hn := t.isOpen.mem_nhds (hu y)
  have hp : t.proj ⁻¹' (ball x r ∩ A) ∈ 𝓝 y.val := by
    apply (t.smoothOn_proj.smoothAt hn).continuousAt
    rw [hg]
    exact (isOpen_ball.inter hA).mem_nhds ⟨y.property.1, hy⟩
  apply mem_of_superset (a.isOpenMap_q.image_mem_nhds (inter_mem hn hp))
  rintro _ ⟨z, ⟨hz, hzr, hza⟩, rfl⟩
  have hb : B (t.proj z) = B x :=
    sub_eq_zero.mp ((map_sub B _ _).symm.trans (t.aligned hz))
  exact ⟨⟨t.proj z, hzr, hb⟩, hza, t.q_proj ..⟩

/-- Strong local contractibility on the free locus. -/
private theorem slc {U : Set E} (hU : IsOpen U) (hf : ∀ x ∈ U, a.Free x) :
    StronglyLocallyContractibleSpace ↥(a.orbitProjection '' U) := by
  refine ⟨fun y => ?_⟩
  obtain ⟨x, hx, he⟩ := y.property
  rw [hasBasis_self]
  intro T hT
  let V := a.orbitProjection '' U
  have hemb := (a.isOpenMap_q U hU).isOpenEmbedding_subtypeVal
  have hn : a.orbitProjection ⁻¹' (Subtype.val '' T) ∈ 𝓝 x := by
    apply a.continuous_q.continuousAt
    rw [he]
    exact hemb.isOpenMap.image_mem_nhds hT
  obtain ⟨S, hxS, hS, hc, hq⟩ := exists_convex_patch ha (hf x hx) hn
  have hv (z : S) : a.orbitProjection z.val ∈ V := by
    obtain ⟨w, _, hw⟩ := hS z.property
    exact hw ▸ w.property
  let f (z : S) : V := ⟨a.orbitProjection z.val, hv z⟩
  have hfe := (hemb.of_comp_iff f).mp hq
  refine ⟨range f, hfe.isOpen_range.mem_nhds ⟨⟨x, hxS⟩, Subtype.ext he⟩,
    hfe.toIsEmbedding.toHomeomorph.contractibleSpace_iff.mp (hc.contractibleSpace ⟨x, hxS⟩), ?_⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨w, hw, he⟩ := hS z.property
  rwa [← show w = f z from Subtype.ext he]

end Quotient

private theorem normed_slc (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    StronglyLocallyContractibleSpace E :=
  .of_bases (fun _ => Metric.nhds_basis_ball)
    (fun x _ hr => (convex_ball _ _).contractibleSpace ⟨x, mem_ball_self hr⟩)

variable {I : Type}

namespace LayerFamily.Comparison
open Yamabe.Cohomology.AlexanderSpanier Fredholm StratumInduction TopologicalSpace

variable {S : LayerFamily I} (h : S.Comparison)
include h

/-- Lifting a compactum of the configuration space into a stabilization,
relative to all solutions in that layer over the compactum. -/
private theorem lift (s : ParameterStage I) (k : ℕ)
    (L : Set (s.parameters × (S.layer k).Configuration))
    (hc : IsCompact L) :
    ∃ (J : Type) (_ : Fintype J) (j : J → I) (g : L → S.M (s.extend j) k),
      Continuous g ∧ ∀ z : S.SolutionSpace s, ∀ hk : z.k = k,
        ∀ hz : (z.p, z.cfg hk) ∈ L, (g ⟨_, hz⟩).val = enlarge j z := by
  obtain ⟨J, hJ, j, g, hg, hgsol⟩ := (h.regular_equations k).liftReg s L hc
  refine ⟨J, hJ, j, S.jr (s.extend j) k ∘ g, ((h.properFamily _).continuous_jr k).comp hg, ?_⟩
  intro z hk hz
  let x : L := ⟨(z.p, z.cfg hk), hz⟩
  have he := hgsol x (z.solution_config hk)
  refine SolutionSpace.eq_of_config_eq (k := k) rfl hk (congrArg Prod.fst he) ?_
  exact (congrArg Prod.snd he).trans (config_enlarge j z hk).symm

/-- A compact set in one stratum can thus be made regular in a larger stage. -/
private theorem stabilize (s : ParameterStage I) (k : ℕ) (K : Set (S.SolutionSpace s))
    (hk : ∀ z ∈ K, z.k = k) (hc : IsCompact K) :
    ∃ (J : Type) (_ : Fintype J) (j : J → I), ∀ z ∈ K, (enlarge j z).reg := by
  let f (z : K) := (z.val.p, z.val.cfg (hk _ z.property))
  have hf : Continuous f :=
    ((h.properFamily s).isEmbedding_config k).continuous.comp
      (continuous_subtype_val.subtype_mk (fun z => hk _ z.property))
  let := isCompact_iff_compactSpace.mp hc
  obtain ⟨J, hJ, j, g, -, hg⟩ := h.lift s k (range f) (isCompact_range hf)
  refine ⟨J, hJ, j, ?_⟩
  intro z hz
  rw [← hg z (hk z hz) (mem_range_self (f := f) ⟨z, hz⟩)]
  exact (g _).property.2

private theorem fiber_zero_top {s : ParameterStage I} {z : S.SolutionSpace s} (hz : z.p = 0) :
    z.k = 0 := by
  obtain ⟨x, hx, _, he⟩ := z.isSol
  rw [hz, EquationLayer.eval_zero] at he
  by_contra hn
  exact (h.start z.k hn).le (show x ∈ _ from ⟨hx, he⟩)

/-- Applying stabilization just once yields an initial stage suitable for
reading the degree: every solution at parameter zero regular. -/
private theorem initial :
    ∃ s : ParameterStage I, ∀ z : S.SolutionSpace s, z.p = 0 → z.reg := by
  let s := ParameterStage.base I
  obtain ⟨J, hJ, j, hj⟩ := h.stabilize s 0 (SolutionSpace.p ⁻¹' {0})
    (fun _ hz => h.fiber_zero_top hz) ((h.properFamily s).proper.isCompact_preimage isCompact_singleton)
  refine ⟨s.extend j, ?_⟩
  intro z hz
  have hr : z ∈ range (enlarge (s := s) j) := by
    rw [range_enlarge]
    exact congrArg Prod.snd hz
  obtain ⟨z, rfl⟩ := hr
  exact hj z (congrArg Prod.fst hz)

private theorem acyclic_prod (s : ParameterStage I) (k : ℕ) (hk : k ≠ 0) (hg : 0 ≤ S.grade k) :
    (cochainComplex (s.parameters × (S.layer k).Configuration)).Vanishes (S.grade k) := by
  let f : C((S.layer k).Configuration, s.parameters × (S.layer k).Configuration) :=
    ⟨fun x => (0, x), continuous_const.prodMk continuous_id⟩
  let g : C(s.parameters × (S.layer k).Configuration, (S.layer k).Configuration) := .snd
  have hfg : (f.comp g).Homotopic (.id _) := by
    exact ⟨{ toFun := fun z => (z.1.val • z.2.1, z.2.2)
             continuous_toFun := ((continuous_subtype_val.comp continuous_fst).smul
               continuous_snd.fst).prodMk continuous_snd.snd
             map_zero_left x := Prod.ext (zero_smul ℝ _) rfl
             map_one_left x := Prod.ext (one_smul ℝ _) rfl }⟩
  intro a ha
  have hp : H.pull f a = 0 := h.acyclic k hk hg _ (ha.H_pull f)
  simpa only [H.pull_id, H.pull_comp, hp, map_zero] using (H.pull_homotopic hfg a).symm

omit h

/-- Assemble all the states of our stack.
States eligible to play are those coming from some oriented stage;
moves chosen by extending stages. -/
private noncomputable def inductionData (h : S.Comparison) : InductionData where
  grading := S.grade
  top := by simp [LayerFamily.grade, EquationLayer.index, h.index]
  admissible a := ∃ s o, a = h.state s o
  stabilize := by
    rintro _ ⟨s, o, rfl⟩ k K hk hc
    obtain ⟨J, hJ, j, hj⟩ := h.stabilize s k K hk hc
    let o' : LinearOrientation (J → ℝ) := Classical.choice inferInstance
    exact ⟨_, ⟨_, _, rfl⟩, h.move s o j o', hj⟩
  lift := by
    rintro _ ⟨s, o, rfl⟩ k hk hg
    let f (z : S.M s k) := (z.val.p, z.val.cfg z.property.1)
    let := ((h.regular_equations k).fredholmEquation 0).aGood.metrizableSpace
    let : StronglyLocallyContractibleSpace (S.layer k).Configuration :=
      slc ((h.regular_equations k).fredholmEquation 0).aGood (h.regular_equations k).openU (h.regular_equations k).free
    let := normed_slc s.parameters
    refine ⟨_, inferInstance, f, inferInstance, inferInstance, h.acyclic_prod s k hk hg, ?_, ?_⟩
    · exact ((h.properFamily s).isEmbedding_config k).continuous.comp
        (continuous_subtype_val.subtype_mk (fun z : S.M s k => z.property.1))
    intro L hc
    obtain ⟨J, hJ, j, g, hg, he⟩ := h.lift s k L hc
    let o' : LinearOrientation (J → ℝ) := Classical.choice inferInstance
    exact ⟨_, ⟨_, _, rfl⟩, h.move s o j o', g, hg,
      fun z hz => Subtype.ext (he z.val z.property.1 hz)⟩

public theorem count_eq_zero_aux (h : S.Comparison) : (S.layer 0).count = 0 := by
  obtain ⟨s, hs⟩ := h.initial
  let o : LinearOrientation s.parameters := Classical.choice inferInstance
  apply h.count_eq_zero_of_trace_vanish s o hs
  intro b hb hc hr _
  exact h.inductionData.trace_zero (h.state s o) ⟨s, o, rfl⟩ b hb hc (fun z hz => ⟨⟨z, hr hz⟩, rfl⟩)

end LayerFamily.Comparison
end Yamabe.Continuation

end OAI

namespace OAI

namespace Yamabe.Continuation.LayerFamily

/-- The middle-layer path comparison theorem, in a form designed for a
comparison from the calibrated endpoint to an ordinary-equations
endpoint which would have empty moduli in every relevant stratum.

Any good stack as in `Comparison` with the second endpoint empty
has vanishing calibrated count at the first endpoint. -/
public theorem Comparison.count_eq_zero {I : Type} {S : LayerFamily I}
    (h : S.Comparison) : (S.layer 0).count = 0 :=
  h.count_eq_zero_aux

end Yamabe.Continuation.LayerFamily

end OAI
