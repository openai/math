module

public import OAI.Yamabe.Continuation.MeasurableIntertwining
public import OAI.Yamabe.Continuation.TransportCharts

namespace OAI

/-!
# Data for intertwining

The transport data consists of vertex values and edge values. Two transport data fit (up to some tolerance)
when related by a single system of changes of frame.
-/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set

namespace Yamabe.Continuation.PerturbedEquations.Observations

/-- Data produced from a configuration. -/
structure TransportValues (X : Type) [TopologicalSpace X] (G V : Type) where
  vertex : X → V
  transport : ConvexChart X → X × X → G

/-- Data for comparing transport data: convex charts, permitted changes of frame, action on vertex values. -/
structure IsometricActionData (X : Type) [TopologicalSpace X] (G V : Type) [Group G]
    [MetricSpace G] [MetricSpace V]
    where
  charts : Set (ConvexChart X)
  structureGroup : Subgroup G
  closed_structureGroup : IsClosed (structureGroup : Set G)
  act : G → V → V
  one (v : V) : act 1 v = v
  mul (g h : G) (v : V) : act (g * h) v = act g (act h v)
  dist_act (g : G) (v w : V) : dist (act g v) (act g w) = dist v w
  continuous_act (v : V) : Continuous (fun g => act g v)

namespace IsometricActionData

variable {X : Type} [TopologicalSpace X] {G V : Type}
  [Group G] [MetricSpace G] [MetricSpace V]
  (l : IsometricActionData X G V)

/-- Test for matching data on a pair. -/
structure IntertwinesWithin (a b : TransportValues X G V) (g : X → G) (e : ℝ) (p : X × X) : Prop where
  mem_structureGroup : g p.1 ∈ l.structureGroup
  vertex : dist (l.act (g p.1) (a.vertex p.1)) (b.vertex p.1) ≤ e
  edge (T : ConvexChart X) : T ∈ l.charts → p ∈ T.pairs →
    dist (g p.2 * a.transport T p) (b.transport T p * g p.1) ≤ e

variable {l} {a b c : TransportValues X G V} {g h : X → G} {e e' : ℝ} {p : X × X}

theorem IntertwinesWithin.congr (H : l.IntertwinesWithin a b g e p)
    (h₁ : g p.1 = h p.1) (h₂ : g p.2 = h p.2) :
    l.IntertwinesWithin a b h e p where
  mem_structureGroup := h₁ ▸ H.mem_structureGroup
  vertex := h₁ ▸ H.vertex
  edge T := h₁ ▸ h₂ ▸ H.edge T

theorem IntertwinesWithin.mono (H : l.IntertwinesWithin a b g e p) (le : e ≤ e') :
    l.IntertwinesWithin a b g e' p where
  mem_structureGroup := H.mem_structureGroup
  vertex := H.vertex.trans le
  edge T hT hp := (H.edge T hT hp).trans le

theorem intertwinesWithin_one
    (hv : dist (a.vertex p.1) (b.vertex p.1) ≤ e)
    (ht : ∀ T ∈ l.charts, p ∈ T.pairs → dist (a.transport T p) (b.transport T p) ≤ e) :
    l.IntertwinesWithin a b 1 e p where
  mem_structureGroup := l.structureGroup.one_mem
  vertex := by simpa only [Pi.one_apply, l.one]
  edge T hT hp := by simpa only [Pi.one_apply, one_mul, mul_one] using ht T hT hp

theorem intertwinesWithin_zero_iff :
    l.IntertwinesWithin a b g 0 p ↔
    g p.1 ∈ l.structureGroup ∧ l.act (g p.1) (a.vertex p.1) = b.vertex p.1 ∧
      ∀ T ∈ l.charts, p ∈ T.pairs → g p.2 * a.transport T p = b.transport T p * g p.1 := by
  constructor
  · intro H
    exact ⟨H.mem_structureGroup, dist_eq_zero.mp (le_antisymm H.vertex dist_nonneg),
      fun T hT hp => dist_eq_zero.mp (le_antisymm (H.edge T hT hp) dist_nonneg)⟩
  · rintro ⟨hg, hv, ht⟩
    exact ⟨hg, (dist_eq_zero.mpr hv).le, fun T hT hp => (dist_eq_zero.mpr (ht T hT hp)).le⟩

variable [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G]

theorem IntertwinesWithin.symm (H : l.IntertwinesWithin a b g e p) :
    l.IntertwinesWithin b a g⁻¹ e p where
  mem_structureGroup := l.structureGroup.inv_mem H.mem_structureGroup
  vertex := by
    rw [Pi.inv_apply, ← l.dist_act (g p.1), ← l.mul, mul_inv_cancel, l.one, dist_comm]
    exact H.vertex
  edge T hT hp := by
    rw [Pi.inv_apply, Pi.inv_apply, ← dist_mul_right _ _ (g p.1), inv_mul_cancel_right,
      ← dist_mul_left (g p.2), mul_assoc, mul_inv_cancel_left, dist_comm]
    exact H.edge T hT hp

theorem IntertwinesWithin.trans (H : l.IntertwinesWithin a b g e p)
    (K : l.IntertwinesWithin b c h e' p) :
    l.IntertwinesWithin a c (h * g) (e + e') p where
  mem_structureGroup := l.structureGroup.mul_mem K.mem_structureGroup H.mem_structureGroup
  vertex := by
    refine (dist_triangle _ _ _).trans (add_le_add ?_ K.vertex)
    rw [Pi.mul_apply, l.mul, l.dist_act]
    exact H.vertex
  edge T hT hp := by
    refine (dist_triangle _ (h p.2 * (b.transport T p * g p.1)) _).trans (add_le_add ?_ ?_)
    · rw [Pi.mul_apply, mul_assoc, dist_mul_left]
      exact H.edge T hT hp
    · rw [Pi.mul_apply, ← mul_assoc, ← mul_assoc, dist_mul_right]
      exact K.edge T hT hp

variable (l)

def rule : MatchingRule (TransportValues X G V) (X × X) (X → G) where
  fit := l.IntertwinesWithin
  refl _ _ := intertwinesWithin_one (dist_self _).le (fun _ _ _ => (dist_self _).le)
  mono := IntertwinesWithin.mono
  symm := IntertwinesWithin.symm
  trans := IntertwinesWithin.trans

variable {l} [IsTopologicalGroup G]

omit [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G] in
theorem closed_intertwinesWithin :
    IsClosed {ge : (X → G) × ℝ | l.IntertwinesWithin a b ge.1 ge.2 p} := by
  rw [isClosed_iff_frequently]
  intro ge h
  simp only [mem_ofPred_eq] at h
  have ev (x : X) : Tendsto (fun y => y.1 x) (𝓝 ge) (𝓝 (ge.1 x)) :=
    ((continuous_apply x).comp continuous_fst).tendsto ge
  refine ⟨?_, ?_, ?_⟩
  · exact l.closed_structureGroup.mem_of_frequently_of_tendsto (h.mono fun _ hy => hy.mem_structureGroup) (ev p.1)
  · have ha := ((l.continuous_act (a.vertex p.1)).tendsto (ge.1 p.1)).comp (ev p.1)
    exact le_of_tendsto_of_tendsto_of_frequently
      (ha.dist tendsto_const_nhds) (continuous_snd.tendsto ge)
      (h.mono fun _ hy => hy.vertex)
  · intro T hT hp
    exact le_of_tendsto_of_tendsto_of_frequently
      (((ev p.2).mul tendsto_const_nhds).dist (tendsto_const_nhds.mul (ev p.1)))
      (continuous_snd.tendsto ge) (h.mono fun _ hy => hy.edge T hT hp)

variable [CompactSpace X] [MeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- At cost zero there is a single regular intertwiner working a.e., if the intertwining
condition based at any convex chart point gives regular local versions. -/
theorem exists_regular_intertwinesWithin [CompactSpace G]
    (Reg : (X → G) → X → Prop)
    (hcongr : ∀ {f g x}, Reg f x → f =ᶠ[𝓝 x] g → Reg g x)
    (hdist : ∀ {f g x}, Reg f x → Reg g x → ContinuousAt (fun y => dist (f y) (g y)) x)
    (hcover : ∀ x, ∃ T ∈ l.charts, x ∈ T.openBallImage)
    (hrad : ∀ T ∈ l.charts, ∀ x ∈ T.openBallImage, ∀ k : G, ∀ z ∈ T.openBallImage,
      Reg (fun y => b.transport T (x, y) * k * (a.transport T (x, y))⁻¹) z)
    (h0 : l.rule.matchingDistance (μ.prod μ) a b = 0) :
    ∃ g, (∀ x, Reg g x) ∧ ∀ᵐ p ∂μ.prod μ, l.IntertwinesWithin a b g 0 p := by
  obtain ⟨g, hg⟩ : ∃ g, ∀ᵐ p ∂μ.prod μ, l.IntertwinesWithin a b g 0 p :=
    l.rule.ae_intertwinesWithin_of_zero (fun _ => closed_intertwinesWithin) h0
  have hreg : ∃ v, (∀ x, Reg v x) ∧ v =ᵐ[μ] g := by
    refine glue_ae Reg hcongr hdist fun z => ?_
    obtain ⟨T, hT, hz⟩ := hcover z
    obtain ⟨x, hx, hxT⟩ :=
      ((frequently_of_ae z (Measure.ae_ae_of_ae_prod hg)).and_eventually
        (T.open_openBallImage.mem_nhds hz)).exists
    refine ⟨T.openBallImage, T.open_openBallImage, hz, _, hrad T hT x hxT (g x), ?_⟩
    refine hx.mono fun y hfit hy => Eq.symm (eq_mul_inv_iff_mul_eq.mpr ?_)
    exact (intertwinesWithin_zero_iff.mp hfit).2.2 T hT ⟨T.openBallImage_closedBallImage hxT, T.openBallImage_closedBallImage hy⟩
  obtain ⟨v, hv, hvg⟩ := hreg
  refine ⟨v, hv, ?_⟩
  filter_upwards [hg, Measure.quasiMeasurePreserving_fst.ae hvg,
    Measure.quasiMeasurePreserving_snd.ae hvg] with p hp h₁ h₂
  exact hp.congr h₁.symm h₂.symm

omit [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G] [IsTopologicalGroup G] [CompactSpace X]
    [MeasurableSpace X] in
/-- Uniform matching for families on compact sets of testing pairs. -/
theorem eventually_intertwinesWithin [T2Space X] (hl : l.charts.Finite)
    {L : Type} [TopologicalSpace L] (z : L → TransportValues X G V) {i : L}
    {P : Set (X × X)} (hP : IsCompact P)
    (hv : ∀ p ∈ P, ContinuousAt
      (fun r : L × (X × X) => dist ((z r.1).vertex r.2.1) ((z i).vertex r.2.1)) (i, p))
    (ht : ∀ T ∈ l.charts, ∀ p ∈ P, p ∈ T.pairs → ContinuousAt
      (fun r : L × (X × X) => dist ((z r.1).transport T r.2) ((z i).transport T r.2)) (i, p))
    (he : 0 < e) :
    ∀ᶠ j in 𝓝 i, ∀ p ∈ P, l.IntertwinesWithin (z j) (z i) 1 e p := by
  have hv' : ∀ᶠ j in 𝓝 i, ∀ p ∈ P, dist ((z j).vertex p.1) ((z i).vertex p.1) ≤ e := by
    refine hP.eventually_forall_of_forall_eventually fun p hp =>
      (hv p hp).tendsto.eventually (p := fun r => r ≤ e) ?_
    exact ge_mem_nhds (by simpa)
  have ht' : ∀ᶠ j in 𝓝 i, ∀ T ∈ l.charts, ∀ p ∈ P ∩ T.pairs,
      dist ((z j).transport T p) ((z i).transport T p) ≤ e := by
    refine hl.eventually_all.mpr fun T hT => ?_
    refine (hP.inter_right T.compact_pairs.isClosed).eventually_forall_of_forall_eventually
      fun p hp => (ht T hT p hp.1 hp.2).tendsto.eventually (p := fun r => r ≤ e) ?_
    exact ge_mem_nhds (by simpa)
  filter_upwards [hv', ht'] with j hvj htj
  intro p hp
  exact intertwinesWithin_one (hvj p hp) (fun T hT hm => htj T hT p ⟨hp, hm⟩)

end IsometricActionData

end Yamabe.Continuation.PerturbedEquations.Observations

end

end

end OAI
