module

public import OAI.Yamabe.Continuation.EvaluatedProbes
public import OAI.Yamabe.Gauge.Configuration
public import OAI.Yamabe.Sobolev.Order
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Clutching.ChernWeil
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.RoundSphere.TopologicalSphere
import Mathlib.Algebra.Module.Submodule.EqLocus
import OAI.Yamabe.Continuation.ProbeSaturation
import OAI.Yamabe.Manifolds.Bundle.CentralGauge
import OAI.Yamabe.Manifolds.ZeroDifferential
import OAI.Yamabe.Manifolds.HalfSpace
import OAI.Yamabe.Manifolds.Lie.Model
import OAI.Yamabe.Monopole.DualityActionLaws
import OAI.Yamabe.Continuation.ProbeEvaluation
import OAI.Yamabe.Continuation.PrescribedValues
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Monopole.Background
import OAI.Yamabe.Monopole.ConfigurationJoin
import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs
import OAI.Yamabe.Clutching.ChargeSplitting
import OAI.Yamabe.Manifolds.Solder.OrientationRegularity
import OAI.Yamabe.Monopole.SpinOriented
import OAI.Yamabe.RoundSphere.BundleClassification

/-!
Finite tuples of observations determine the stabilizer of a configuration.
-/

namespace OAI

noncomputable section

/-!
## Central splitting

An effective gauge element fixing at least two dimensions pointwise
at each simple adjoint node is forced into the center,
the product of the circle and the trilinear flip.
-/

namespace Yamabe.Monopole.GaugeGroup

open scoped Yamabe.NormedInstances

theorem split_of_sign (g : GaugeGroup)
    (h : ∀ x, proj x = g → ∀ i, CoveringGaugeGroup.pr i x = 1 ∨ CoveringGaugeGroup.pr i x = -1) :
    ∃ c, g = circle c ∨ g = circle c * triFlip := by
  -- Normalize the first two signs using the ineffective kernel.
  obtain ⟨x, hx⟩ := proj_surjective g
  obtain ⟨y, hy, h₀⟩ : ∃ y, proj y = g ∧ CoveringGaugeGroup.pr 0 y = 1 := by
    rcases h x hx 0 with e | e
    · exact ⟨x, hx, e⟩
    · exact ⟨x * k1, by rw [map_mul, hx, proj_k1, mul_one], by simp [k1, e]⟩
  obtain ⟨z, hz, hz₀, hz₁⟩ :
      ∃ z', proj z' = g ∧ CoveringGaugeGroup.pr 0 z' = 1 ∧ CoveringGaugeGroup.pr 1 z' = 1 := by
    rcases h y hy 1 with e | e
    · exact ⟨y, hy, h₀, e⟩
    · exact ⟨y * k2, by rw [map_mul, hy, proj_k2, mul_one],
        by simp [k2, h₀], by simp [k2, e]⟩
  have split : g = circle (CoveringGaugeGroup.last z) * node 2 (CoveringGaugeGroup.pr 2 z) := by
    rw [← hz, ← proj_circle, ← proj_incl, ← map_mul]
    apply congrArg
    apply CoveringGaugeGroup.ext
    · intro i
      fin_cases i <;> simp [hz₀, hz₁]
    · simp
  refine ⟨CoveringGaugeGroup.last z, ?_⟩
  rcases h z hz 2 with e | e
  · exact Or.inl (by simpa [e] using split)
  · exact Or.inr (by simpa [e, node_neg_one] using split)

theorem center_split_of_fixed (g : GaugeGroup)
    (V : Fin 3 → Submodule ℝ ImaginaryQuaternion)
    (hd : ∀ i, 1 < Module.finrank ℝ (V i))
    (hf : ∀ i v, v ∈ V i → adNode i g v = v) :
    ∃ c, g = circle c ∨ g = circle c * triFlip := by
  refine split_of_sign g (fun x hx i => ?_)
  have le : V i ≤ Sp1.fixed (CoveringGaugeGroup.pr i x) := by
    intro v hv
    rw [Sp1.mem_fixed, ← adNode_proj, hx]
    exact hf i v hv
  refine or_iff_not_imp_left.mpr fun e => ?_
  by_contra e'
  exact (hd i).not_ge
    ((Submodule.finrank_mono le).trans (Sp1.finrank_fixed_le_one e e'))

end Yamabe.Monopole.GaugeGroup

namespace Yamabe.Continuation.ResolventProbe.PointwiseSpan

open Manifolds Monopole
open scoped Yamabe.NormedInstances

variable {ι : Type*}

/-- Projection of the probe representation to one simple adjoint node. -/
def adPr (i : Fin 3) : AuxiliaryFiber →L[ℝ] ImaginaryQuaternion :=
  GaugeAlgebra.pr i ∘L AuxiliaryFiber.ad

theorem adPr_uRep (i : Fin 3) (k : SpinGaugeGroup) (u : AuxiliaryFiber) :
    adPr i (uRep k u) = SpinGaugeGroup.adNode i k (adPr i u) := by
  rw [adPr, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ad_uRep,
    SpinGaugeGroup.pr_adGauge]

theorem tri_zero_of_fixed (z : Circle) (v : Spinor)
    (h : Spinor.gauge (GaugeGroup.circle z * GaugeGroup.triFlip) v = v) :
    Spinor.tri v = 0 := by
  have htri := congrArg Spinor.tri h
  rw [← Spinor.gauge_tri, map_mul] at htri
  have hf : Spinor.gauge GaugeGroup.triFlip (Spinor.tri v) = Spinor.tri v :=
    (Spinor.gauge (GaugeGroup.circle z)).injective (htri.trans
      (Spinor.fixed_circle z (Spinor.charged_tri v)).symm)
  simpa using (Spinor.fixed_triFlip_iff _).mp hf

/-- Pick a finite subfamily testing containment in any submodule. -/
theorem finite_pick {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (v : ι → E) :
    ∃ S : Finset ι, ∀ P : Submodule ℝ E, (∀ i ∈ S, v i ∈ P) → ∀ i, v i ∈ P := by
  obtain ⟨t, ht, -, he, -⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℝ (Set.range v)
  obtain ⟨s, -, hs, hs'⟩ := t.finite_toSet.exists_subset_finite_image_eq
    (f := v) (s := Set.univ) (by rwa [Set.image_univ])
  refine ⟨hs.toFinset, fun P h i => ?_⟩
  have hspan : Submodule.span ℝ (Set.range v) ≤ P := by
    rw [← he, ← hs', Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact h j (hs.mem_toFinset.mpr hj)
  exact hspan (Submodule.subset_span (Set.mem_range_self i))

/- Criterion for a family in the probe representation.
We don't assume it arises from probe values yet;
`p` is an arbitrary condition for requiring trivial stabilizer. -/
theorem finite_stab (u : ι → AuxiliaryFiber)
    (hd : ∀ i, 1 < Module.finrank ℝ
      (Submodule.span ℝ (Set.range fun s => adPr i (u s))))
    (ht : ∃ s, Spinor.tri (AuxiliaryFiber.pos (u s)) ≠ 0)
    {p : Prop} (hc : p → ∃ s, Spinor.charged (AuxiliaryFiber.pos (u s)) ≠ 0) :
    ∃ S : Finset ι,
      (∃ s ∈ S, AuxiliaryFiber.tri (u s) ≠ 0) ∧
      ∀ g : GaugeGroup,
        (∀ s ∈ S, uRep (SpinGaugeGroup.gauge g) (u s) = u s) →
        (∃ z, g = GaugeGroup.circle z) ∧ (p → g = 1) := by
  obtain ⟨s₀, ht⟩ := ht
  obtain ⟨S, hS⟩ := finite_pick u
  refine ⟨S, ?_, fun g h => ?_⟩
  · by_contra! hz
    apply ht
    rw [← AuxiliaryFiber.tri_apply]
    exact hS (AuxiliaryFiber.tri.toLinearMap.eqLocus 0) hz s₀
  -- Apply the test property to the fixed subspace.
  have hfix (s : ι) : uRep (SpinGaugeGroup.gauge g) (u s) = u s :=
    hS ((uRep (SpinGaugeGroup.gauge g)).toLinearMap.eqLocus .id) h s
  have hmat (s : ι) : Spinor.gauge g (AuxiliaryFiber.pos (u s)) = AuxiliaryFiber.pos (u s) := by
    rw [← SpinGaugeGroup.pos_gauge, ← pos_uRep, hfix]
  let V (i : Fin 3) := Submodule.span ℝ (Set.range fun s => adPr i (u s))
  -- Thus g fixes even the projected spans pointwise.
  have hV (i) : V i ≤ (GaugeGroup.adNode i g).toLinearMap.eqLocus .id := by
    unfold V
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    change GaugeGroup.adNode i g (adPr i (u s)) = adPr i (u s)
    rw [← SpinGaugeGroup.adNode_gauge, ← adPr_uRep, hfix]
  -- Split g as a circle element times an optional flip. A nonzero charged value
  -- rules out nonidentity circle; a nonzero trilinear value rules out the flip.
  rcases GaugeGroup.center_split_of_fixed g V hd (fun i _ hv => hV i hv) with ⟨z, rfl | rfl⟩
  · refine ⟨⟨z, rfl⟩, fun hp => ?_⟩
    obtain ⟨s, hs⟩ := hc hp
    have : z = 1 := by
      by_contra hz
      exact hs ((Spinor.fixed_circle_iff hz _).mp (hmat s))
    rw [this, map_one]
  · exact False.elim (ht (tri_zero_of_fixed _ _ (hmat s₀)))

end Yamabe.Continuation.ResolventProbe.PointwiseSpan

/-!
## Constant rank and lines

A family of sections whose values span a subspace of dimension one
at every point determines a projective section.
-/

namespace Yamabe.Continuation.ResolventProbe.PointwiseSpan

open Manifolds Filter Topology
open scoped Yamabe.NormedInstances

variable {X F : Type} [TopologicalSpace X] [Space X]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {P : VectorBundle X F} {ι : Type*} {n : ℕ∞}

theorem eventually_nonzero {x : X} {v : X → F}
    (hv : P.SmoothSectionAt n v x) (hnz : v x ≠ 0) : ∀ᶠ y in 𝓝 x, v y ≠ 0 := by
  let g (y) := (P.frame x y).symm (v y)
  have hc : ContinuousAt g x := SmoothAt.continuousAt (n := n) hv
  have hg : g x ≠ 0 := by simpa [g] using hnz
  simpa only [g, ne_eq, map_eq_zero_iff _ (ContinuousLinearEquiv.injective _)] using
    (hc.eventually_ne hg)

theorem exists_nonzero {v : ι → F}
    (hn : Submodule.span ℝ (Set.range v) ≠ ⊥) : ∃ s, v s ≠ 0 := by
  by_contra! hz
  apply hn
  refine bot_unique (Submodule.span_le.mpr ?_)
  rintro _ ⟨s, rfl⟩
  exact hz s

theorem hasLine_of_sections (v : ι → X → F)
    (hv : ∀ s, P.SmoothSection n (v s))
    (hd : ∀ x, Module.finrank ℝ (Submodule.span ℝ (Set.range fun s => v s x)) = 1) :
    P.HasLineSubbundle := by
  refine ⟨fun x => Submodule.span ℝ (Set.range fun s => v s x), fun x => ?_⟩
  have hne : Submodule.span ℝ (Set.range fun s => v s x) ≠ ⊥ := by
    intro e
    have k := hd x
    rw [e] at k
    simp at k
  obtain ⟨s, hs⟩ := exists_nonzero hne
  -- One section nonzero at x still spans in a neighborhood.
  refine ⟨v s, hs, ((eventually_nonzero (hv s x) hs).mono fun y hy => ?_)⟩
  exact ⟨(hv s y).of_le bot_le, eq_span_singleton_of_mem_of_finrank_eq_one (hd y)
    (Submodule.subset_span (Set.mem_range_self s)) hy⟩

end Yamabe.Continuation.ResolventProbe.PointwiseSpan

/-!
## Stabilizers forced by saturation

The rank, no-line, and curvature inputs here are isolated from
the Sobolev and sphere settings.
-/

namespace Yamabe.Continuation.ResolventProbe.PointwiseSpan

open Manifolds Monopole
open scoped Yamabe.NormedInstances

venue X (Rn 4)
variable [Boundaryless X] [CompactSpace X] [ConnectedSpace X]
variable {P : Bundle X SO4} {B : Bundle X SpinGaugeGroup} {q : Equation X} {c : Configuration X}

/-- Enough starting prescriptions to pick out any input component
at any point and input value. -/
def Starts (P : Bundle X SO4) : Prop :=
  ∀ (y : X) (v : InputFiber) (j : Fin 3), ∃ f : InitialSource P, f.f y v = AuxiliaryFiber.mk (v.1 j) v.2

/- Rank one is impossible by absence of lines and constancy of rank.
Rank zero is impossible because then every starting prescription on our
configuration has value with zero projection to the adjoint of that node.
But we can start with any triple component of F⁺ at any chosen point;
thus all such components vanish in projection, contradicting `hf`. -/
omit [MeasurableSpace X] [BorelSpace X] in
theorem node_rank (hs : SaturationHypotheses P q B c) (hp : Starts P)
    (i : Fin 3)
    (hf : ¬ ∀ y, DualityComponents.node (some i) (q.Fplus B c.A y) = 0)
    (hl : ¬ (B.push (SpinGaugeGroup.adNode i)).HasLineSubbundle)
    (x : X) :
    1 < Module.finrank ℝ (projSpan P q B c (adPr i) x) := by
  have sat := hs.saturation (SpinGaugeGroup.adNode i) (adPr i) (SpinGaugeGroup.norm_adNode i) (adPr_uRep i)
  by_contra! hdim
  rcases hdim.eq_or_lt with he | hz
  · exact hl (hasLine_of_sections _ sat.regular (fun y => (sat.rank_eq y x).trans he))
  · have hb : projSpan P q B c (adPr i) x = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp hz)
    refine hf (fun y => DualityComponents.ext fun j => ?_)
    obtain ⟨f, he⟩ := hp y (input q B c y) j
    have hw := sat.start_zero hb f y
    rw [he, adPr, ContinuousLinearMap.comp_apply, AuxiliaryFiber.ad_mk] at hw
    change GaugeAlgebra.pr i (q.Fplus B c.A y j) = 0 at hw
    rw [DualityComponents.node_apply, DualityComponents.zero_apply, ← GaugeAlgebra.incl_pr, hw, map_zero]

/- Similarly, zero rank in one of the spinor sectors is impossible if the
spinor doesn't vanish identically in that sector. -/
omit [MeasurableSpace X] [BorelSpace X] in
theorem spinor_seed (hs : SaturationHypotheses P q B c) (hp : Starts P)
    (π : Spinor →L[ℝ] Spinor)
    (hπ : ∀ k v, π (SpinGaugeGroup.pos k v) = SpinGaugeGroup.pos k (π v))
    (h : ∃ y, π (c.v y) ≠ 0)
    (x : X) :
    ∃ s : IteratedProbe P, π (AuxiliaryFiber.pos (s.eval q B c x)) ≠ 0 := by
  have sat := hs.saturation SpinGaugeGroup.pos (π ∘L AuxiliaryFiber.pos) SpinGaugeGroup.norm_pos (by
    intro k u
    rw [ContinuousLinearMap.comp_apply, pos_uRep, hπ]
    rfl)
  obtain ⟨y, hy⟩ := h
  have hn : projSpan P q B c (π ∘L AuxiliaryFiber.pos) x ≠ ⊥ := by
    intro hb
    obtain ⟨f, he⟩ := hp y (input q B c y) 0
    have hw := sat.start_zero hb f y
    rw [he, ContinuousLinearMap.comp_apply, AuxiliaryFiber.pos_mk] at hw
    exact hy hw
  exact exists_nonzero hn

omit [MeasurableSpace X] [BorelSpace X] in
theorem tuple_of_saturation (hs : SaturationHypotheses P q B c) (hp : Starts P)
    (hf : ∀ i : Fin 3, ¬ ∀ y, DualityComponents.node (some i) (q.Fplus B c.A y) = 0)
    (hl : ∀ i : Fin 3, ¬ (B.push (SpinGaugeGroup.adNode i)).HasLineSubbundle)
    (ht : ∃ y, Spinor.tri (c.v y) ≠ 0)
    (x : X) :
    ∃ S : Finset (IteratedProbe P),
      (∃ s ∈ S, AuxiliaryFiber.tri (s.eval q B c x) ≠ 0) ∧
      ∀ g : GaugeGroup,
        (∀ s ∈ S, uRep (SpinGaugeGroup.gauge g) (s.eval q B c x) = s.eval q B c x) →
        (∃ z, g = GaugeGroup.circle z) ∧
        ((∃ y, Spinor.charged (c.v y) ≠ 0) → g = 1) :=
  finite_stab (fun s : IteratedProbe P => s.eval q B c x)
    (fun i => node_rank hs hp i (hf i) (hl i) x)
    (spinor_seed hs hp Spinor.tri SpinGaugeGroup.tri_pos ht x)
    (fun hc => spinor_seed hs hp Spinor.charged SpinGaugeGroup.charged_pos hc x)

end Yamabe.Continuation.ResolventProbe.PointwiseSpan

/-!
## Constancy of a central stabilizer, given pointwise circle membership.
-/

namespace Yamabe.Continuation.ResolventProbe.PointwiseSpan

open Manifolds Monopole
open scoped Yamabe.NormedInstances LieCharts

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Unparameterized X] [RegularModel X 1] [Boundaryless X]
  [PreconnectedSpace X]

theorem circle_gauge_const {B : Bundle X SpinGaugeGroup} {c : Configuration X}
    {k : X → SpinGaugeGroup}
    (hk : B.SmoothBundleMap B 1 k) (hc : ∀ x, ∃ z, k x = SpinGaugeGroup.gauge (GaugeGroup.circle z))
    (hf : B.act B k c = c) (x y : X) : k x = k y := by
  have hcom (x) (a : SpinGaugeGroup) : Commute a (k x) := by
    obtain ⟨z, hz⟩ := hc x
    rw [hz]
    exact SpinGaugeGroup.commute_circle a z
  let b := (SpinGaugeGroup.adj ∘ k)⁻¹
  have hsm : Smooth 1 b :=
    ((SpinGaugeGroup.adj.smooth.of_le le_top).comp ((B.smoothBundleMap_iff_of_commute hcom).mp hk)).ginv
  -- Central gauge stabilizing the configuration: connection rule forces zero derivative.
  have hd (x) : Lie.logDerivative b x = 0 := by
    have e := (B.act_A_of_commute c hcom x).symm
    rw [hf] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  have e := inv_inj.mp (hsm.is_const_of_diff_eq_zero hd x y)
  change SpinGaugeGroup.adj (k x) = SpinGaugeGroup.adj (k y) at e
  obtain ⟨z, hz⟩ := hc x
  obtain ⟨w, hw⟩ := hc y
  rw [hz, hw] at e ⊢
  -- Thus k is constant mod the kernel of `SpinGaugeGroup.adj`, which meets the circle trivially.
  rw [SpinGaugeGroup.adj_gauge, SpinGaugeGroup.adj_gauge, AdjointGaugeGroup.proj_circle, AdjointGaugeGroup.proj_circle] at e
  rw [AdjointGaugeGroup.circle_injective e]

end Yamabe.Continuation.ResolventProbe.PointwiseSpan

/-! ## Assembly -/

public section

namespace Yamabe.Continuation.ResolventProbe

open PointwiseSpan

open Manifolds Monopole Sobolev Gauge RoundSphere Clutching
open scoped Yamabe.NormedInstances

venue X (Rn 4)
variable [Boundaryless X] [CompactSpace X] [ConnectedSpace X]
variable {P : Bundle X SO4} {B : Bundle X SpinGaugeGroup} {q : Equation X} {c : Configuration X}
variable {m : ℕ} [HighOrder m]

/- To realize a single component of the self-dual triple as an adjoint value
(and retain the spinor), it's enough that the gauge stabilizer of the input
also fixes that value. But the stabilizer fixes each component of the triple
since we are considering only gauges (no rotation). -/
omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] [ConnectedSpace X] in
private theorem starts (hP : P.Regular ⊤) : Starts P := by
  intro y v j
  refine exists_start hP y (fun g hg => ?_)
  rw [inRep_apply] at hg
  have hs : SpinGaugeGroup.selfDual (SpinGaugeGroup.gauge g) v.1 = v.1 := congrArg Prod.fst hg
  have hv : SpinGaugeGroup.pos (SpinGaugeGroup.gauge g) v.2 = v.2 := congrArg Prod.snd hg
  rw [uRep_apply, AuxiliaryFiber.ad_mk, AuxiliaryFiber.pos_mk, hv, SpinGaugeGroup.adGauge_gauge, ← SpinGaugeGroup.selfDual_gauge_apply, hs]

omit [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X] in
private theorem sat_setup (hB : B.Regular ⊤) (hr : B.rotationBundle = P) (hq : q.RegularBackground P)
    (hc : SobolevConfig B (m + 1) c) : SaturationHypotheses P q B c := by
  have hP : P.Regular ⊤ := hr ▸ hB.rotationBundle
  refine ⟨hB, hq.metric hP, ?_, fun s => s.c2_eval hB hr hq hc, fun s => s.helm_eval hB hr hq hc⟩
  have ha : B.rotationBundle.SmoothConnection ⊤ q.rotationConnection := by
    rw [hr]
    exact fun y => hq.alpha y trivial
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  exact (Bundle.smoothConnection_joinConn_iff (hB.of_le le_top)).mpr
    ⟨ha.of_le le_top, hc.xSm.A.of_le (by decide)⟩

/-- At any point, a finite tuple of probe values restricts its pointwise
stabilizer to the central circle. If the configuration has charged
spinor not identically zero, even this stabilizer is trivial. -/
theorem exists_stab_tuple (hs : TopologicalSphere X)
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P) (hq : q.RegularBackground P)
    (hn : ∀ i : Fin 3, charge q.solderForm.orient B.adjointGaugeBundle (some i) < 0)
    (hc : SobolevConfig B (m + 1) c)
    (ht : ∃ y, Spinor.tri (c.v y) ≠ 0)
    (x : X) :
    ∃ S : Finset (IteratedProbe P),
      (∃ s ∈ S, AuxiliaryFiber.tri (s.eval q B c x) ≠ 0) ∧
      ∀ g : GaugeGroup,
        (∀ s ∈ S, uRep (SpinGaugeGroup.gauge g) (s.eval q B c x) = s.eval q B c x) →
        (∃ z, g = GaugeGroup.circle z) ∧
        ((∃ y, Spinor.charged (c.v y) ≠ 0) → g = 1) := by
  have hP : P.Regular ⊤ := hr ▸ hB.rotationBundle
  have hθ : P.SmoothSolder ⊤ q.solderForm := fun y => hq.solder y trivial
  refine tuple_of_saturation (sat_setup hB hr hq hc) (starts hP) (fun i => ?_)
    (fun i => hs.noLine hθ.orient hB i (hn i).ne) ht x
  intro hf
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  -- ASD in this node would contradict its negative charge by Chern-Weil.
  exact (hn i).not_ge (charge_nonneg_of_Fplus_zero hP hθ hB.adjointGaugeBundle hc.xSm.A hf)

/-- Any gauge transformation stabilizing the configuration is constant,
central-circle-valued, and trivial unless the charged spinor vanishes. -/
theorem config_stabilizer (hs : TopologicalSphere X)
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P) (hq : q.RegularBackground P)
    (hn : ∀ i : Fin 3, charge q.solderForm.orient B.adjointGaugeBundle (some i) < 0)
    (hc : SobolevConfig B (m + 1) c)
    (ht : ∃ y, Spinor.tri (c.v y) ≠ 0)
    {k : X → SpinGaugeGroup} (hk : B.SmoothBundleMap B 2 k)
    (hv : ∀ y, SpinGaugeGroup.rot (k y) = 1)
    (hf : B.act B k c = c) :
    (∃ z, k = fun _ => SpinGaugeGroup.gauge (GaugeGroup.circle z)) ∧
    ((∃ y, Spinor.charged (c.v y) ≠ 0) → k = 1) := by
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  have hc1 : B.SmoothConfig 1 c := hc.xSm_of_le 1 ((by decide : 1 + 3 ≤ 16).trans (high_order _))
  have hkx (x : X) : ∃ z, k x = SpinGaugeGroup.gauge (GaugeGroup.circle z) := by
    obtain ⟨_, _, hT⟩ := exists_stab_tuple hs hB hr hq hn hc ht x
    have ex := SpinGaugeGroup.gauge_vert_of_rot_eq_one (hv x)
    -- Gauge covariance: k fixes every probe field, so its value at x fixes the tuple.
    have hm (s : IteratedProbe P) :
        uRep (SpinGaugeGroup.gauge (SpinGaugeGroup.vert (k x))) (s.eval q B c x) = s.eval q B c x := by
      rw [ex]
      have e := s.eval_act hB hr hq hc1 hB hr hk hv
      rw [hf] at e
      exact (congrFun e x).symm
    obtain ⟨z, hz⟩ := (hT _ (fun s _ => hm s)).1
    exact ⟨z, by rw [← hz, ex]⟩
  obtain ⟨x, _⟩ := ht
  obtain ⟨z, hz⟩ := hkx x
  have ek : k = fun _ => SpinGaugeGroup.gauge (GaugeGroup.circle z) :=
    funext (fun y => (circle_gauge_const (hk.of_le (by decide)) hkx hf y x).trans hz)
  refine ⟨⟨z, ek⟩, ?_⟩
  rintro ⟨y, hy⟩
  rw [ek] at hf ⊢
  have hz1 : z = 1 := by
    by_contra he
    exact hy ((B.act_circle_fixed_iff c he).mp hf y)
  rw [hz1, map_one, map_one]
  rfl

end Yamabe.Continuation.ResolventProbe

end

end

end OAI
