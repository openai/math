module

public import OAI.Yamabe.Continuation.SmoothObservations
public import OAI.Yamabe.Manifolds.Bundle.ParallelTransport
public import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Bundle.RadialGauge

namespace OAI

/-!
# Edge transports
-/

@[expose] public section
noncomputable section

set_option maxSynthPendingDepth 8

open Filter Topology MeasureTheory Set

namespace Yamabe.Continuation.PerturbedEquations.Observations

open Manifolds
open scoped Yamabe.NormedInstances

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]

variable
  {G : Type} [Group G] [MetricSpace G] [Space G] [LieGroup G]
  [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G]
  {H : Type} [Group H] [TopologicalSpace H] [Space H] [SmoothGroup H] [T2Space H]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "J" => Set.Icc (0 : ℝ) 1

def transportValues (P : Bundle X G) (A : Connection X G) (v : X → V) : TransportValues X G V where
  vertex := v
  transport T p := P.parallelTransport A (T.chartSegment p)

section Smooth

variable {Y E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [Space Y] [Model Y E] [RegularModel Y ⊤]
  {Z : Type} [TopologicalSpace Z] [Space Z]
  {P : Bundle Y G} {n : ℕ∞} {A : Connection Y G} {U : Set Y}
  {γ : Z → ℝ → Y} {s : Set Z}

omit [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G] in
private theorem ha_PT {z : Z} {f g : Z → Y}
    (hP : P.Regular ⊤) (hU : IsOpen U) (hA : P.SmoothConnectionOn n A U)
    (hs : s ∈ 𝓝 z) (hγ : SmoothOn ⊤ (Function.uncurry γ) (s ×ˢ J))
    (hm : MapsTo (γ z) J U)
    (hf : EqOn (fun z => γ z 0) f s) (hg : EqOn (fun z => γ z 1) g s) :
    (P.pull f).SmoothBundleMapAt (P.pull g) n (fun z => P.parallelTransport A (γ z)) z := by
  have hc : ∀ᶠ z' in 𝓝 z, ∀ t ∈ J, (z', t) ∈ s ×ˢ J → γ z' t ∈ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hcont := hγ.continuousOn (z, t) ⟨mem_of_mem_nhds hs, ht⟩
    exact eventually_nhdsWithin_iff.mp
      (hcont.tendsto.eventually (hU.mem_nhds (hm ht)))
  let S := s ∩ {z | MapsTo (γ z) J U}
  have hsub : S ⊆ s := inter_subset_left
  have hn : S ∈ 𝓝 z := by
    filter_upwards [hs, hc] with _ hz he
    exact ⟨hz, fun t ht => he t ht ⟨hz, ht⟩⟩
  have hsm := hγ.mono (prod_mono hsub (Subset.refl J))
  have hmaps : MapsTo (Function.uncurry γ) (S ×ˢ J) U := fun _ h => h.1.2 h.2
  have h : (P.pull (fun z => γ z 0)).SmoothBundleMapOn (P.pull (fun z => γ z 1)) n
      (fun z => P.parallelTransport A (γ z)) S := by
    exact hA.smoothBundleMapOn_parallelTransport (uniqueDiffOnLeaves_of_isOpen hU) (hP.of_le le_top).regularOn (hsm.of_le le_top) hmaps
  exact ((P.agreesOn_pull (hf.mono hsub)).smoothBundleMapOn (P.agreesOn_pull (hg.mono hsub)) h).smoothBundleMapAt hn

end Smooth

namespace TransportData

variable (r : TransportData X G H V) {P : Bundle X G}

omit [SmoothGroup H] [T2Space H] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [CompactSpace X] [Boundaryless X] [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ
    G] in
/-- Smooth parallel transport from smooth fields. -/
theorem smoothTransport_emit {A : Connection X G} {v : X → V}
    (hP : P.Regular ⊤) (hA : P.SmoothConnection ⊤ A) (hv : (P.push r.rep).SmoothSection ⊤ v) :
    r.SmoothTransport P (transportValues P A v) := by
  refine ⟨hv, fun T hT p hp => ?_⟩
  exact ha_PT hP isOpen_univ (fun x _ => hA x) ((T.open_image.prod T.open_image).mem_nhds hp)
    (r.cover.smooth hT).smoothOn_edge_joint (mapsTo_univ _ _)
    (fun _ h => T.start h) (fun _ h => T.finish h)

omit [SmoothGroup H] [T2Space H] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [CompactSpace X] [Boundaryless X] [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ
    G] in
/-- Family version, with continuous parameters. -/
theorem continuousTransportAt_emit {L : Type} [TopologicalSpace L]
    {A : Connection (Param L × X) G} {v : Param L × X → V}
    {U : Set (Param L × X)} {i : Param L} {K : Set X}
    (hP : P.Regular ⊤) (hU : IsOpen U) (hi : ∀ x ∈ K, (i, x) ∈ U)
    (hA : (P.pull Prod.snd).SmoothConnectionOn 0 A U) (hv : ((P.push r.rep).pull Prod.snd).SmoothSectionOn 0 v U) :
    r.ContinuousTransportAt P K i (fun l => transportValues P (fun x => A (l,x)) (fun x => v (l,x))) := by
  refine ⟨fun x hx => hv.smoothSectionAt (hU.mem_nhds (hi x hx)), fun T hT p hp hm => ?_⟩
  let s : Set (Param L × (X × X)) := Prod.snd ⁻¹' (T.image ×ˢ T.image)
  have hs : s ∈ 𝓝 (i, p) := continuousAt_snd.preimage_mem_nhds
    ((T.open_image.prod T.open_image).mem_nhds (T.pairs_image hp))
  let γ (z : Param L × (X × X)) (t : ℝ) := (z.1, T.chartSegment z.2 t)
  have hγ : SmoothOn ⊤ (Function.uncurry γ) (s ×ˢ J) := by
    have he := (r.cover.smooth hT).smoothOn_edge_joint.comp
      ((smoothOn_fst (u := s ×ˢ J)).snd.prodMk smoothOn_snd)
      (fun _ h => h)
    exact smoothOn_fst.fst.prodMk he
  have hf : EqOn (fun z => γ z 0) (fun z => (z.1, z.2.1)) s :=
    fun _ h => Prod.ext rfl (T.start h)
  have hg : EqOn (fun z => γ z 1) (fun z => (z.1, z.2.2)) s :=
    fun _ h => Prod.ext rfl (T.finish h)
  have h := ha_PT (hP.pull smooth_snd) hU hA hs hγ (fun t ht => hi _ (hm ht)) hf hg
  -- Combined and sliced parallelTransport agree definitionally since diff ignores the parameter component.
  exact h

variable {Q : Bundle X G} {A B : Connection X G} {g : X → G} {U : Set X} {n : ℕ∞}

omit [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G] [SmoothGroup H] [T2Space H] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [CompactSpace X]
    [Boundaryless X] in
/-- Naturality for any edge in the working region U. -/
theorem edge_gauge (hP : P.Regular ⊤) (hQ : Q.Regular ⊤) (hU : IsOpen U)
    (hA : P.SmoothConnectionOn n A U) (hg : P.SmoothBundleMapOn Q 1 g U)
    (he : EqOn (P.gaugeWithin Q g A U) B U)
    {T} (hT : T ∈ r.cover.charts) {p} (hp : p ∈ T.image ×ˢ T.image)
    (hm : MapsTo (T.chartSegment p) J U) :
    g p.2 * P.parallelTransport A (T.chartSegment p) = Q.parallelTransport B (T.chartSegment p) * g p.1 := by
  have hγ := ((r.cover.smooth hT).smoothOn_edge hp).of_le (show 1 ≤ (⊤ : ℕ∞) from le_top)
  rw [← uIcc_of_le zero_le_one] at hγ hm
  have h : Q.parallelTransport B (T.chartSegment p) =
      g (T.chartSegment p 1) * P.parallelTransport A (T.chartSegment p) * (g (T.chartSegment p 0))⁻¹ := by
    exact Bundle.parallelTransportAlong_gaugeWithin (uniqueDiffOnLeaves_of_isOpen hU) (hP.of_le le_top).regularOn
      (hQ.of_le le_top).regularOn hA hg he.symm hγ hm
  rw [h, T.finish hp, T.start hp, inv_mul_cancel_right]

omit [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G] [SmoothGroup H] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [CompactSpace X]
    [Boundaryless X] in
/-- Agreement after a local gauge change. -/
theorem agree_gauge {a b : X → V} {K : Set X}
    (hP : P.Regular ⊤) (hQ : Q.Regular ⊤) (hU : IsOpen U) (hK : K ⊆ U)
    (hA : P.SmoothConnectionOn n A U) (hg : P.SmoothBundleMapOn Q 1 g U)
    (he : EqOn (P.gaugeWithin Q g A U) B U)
    (hv : EqOn (fun x => r.rep (g x) (a x)) b U)
    (hr : ∀ x ∈ U, r.rot (g x) = 1) :
    r.Agree K (transportValues P A a) (transportValues Q B b) := by
  refine ⟨g, fun p hw => IsometricActionData.intertwinesWithin_zero_iff.mpr ?_⟩
  refine ⟨hr _ (hK hw.1), hv (hK hw.1), fun T hT hp => ?_⟩
  exact r.edge_gauge hP hQ hU hA hg he hT (T.pairs_image hp)
    ((hw.2 T hT hp).mono_right hK)

end TransportData

end Yamabe.Continuation.PerturbedEquations.Observations

end

end

end OAI
