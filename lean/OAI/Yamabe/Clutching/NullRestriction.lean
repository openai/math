module

public import OAI.Yamabe.Clutching.MarkedFilling
public import Mathlib.Topology.Homotopy.Contractible
public import OAI.Yamabe.Rn.Coordinates
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.Manifolds.Tube.Domains
import OAI.Yamabe.Manifolds.Bundle.Homotopy
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Continuity
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.ProductModel
import Mathlib.Tactic.Group

namespace OAI

/-!
# A gauge on a spherical filling restricts trivially up to homotopy

Over the complement of a point outside the cap we have a trivializing
frame for the bundle, so in this frame the gauge is nullhomotopic
(domain contractible, group path connected). Restrict and conjugate
by change to cap frame; nullhomotopy survives.
-/

namespace Yamabe.Clutching.MarkedFillings.NullRestriction

open Set Yamabe.Manifolds

/-! First the purely topological argument. -/

section Topological

variable {X D G : Type*} [TopologicalSpace X] [TopologicalSpace D]
variable [TopologicalSpace G] [Group G] [PathConnectedSpace G]

private theorem null_contractible [ContractibleSpace X]
    {f : X → G} (hf : Continuous f) : TorusCap.HomotopicToOne f := by
  apply (TorusCap.HomotopicToOne.iff_homotopic ⟨f, hf⟩).mpr
  obtain ⟨q, hq⟩ := (id_nullhomotopic X).comp_right ⟨f, hf⟩
  exact hq.trans (ContinuousMap.homotopic_const_iff.mpr
    (PathConnectedSpace.joined q 1))

variable [IsTopologicalGroup G]

/-- `fr` gives local frames in which the gauge `u`, the cap
identification `v`, and the global frame `f` on `s` are continuous. -/
private theorem null_raw {s : Set X} [ContractibleSpace s]
    {j : D → X} {u f : X → G} {v : D → G}
    (fr : X → X → G) (hj : Continuous j) (hjs : ∀ d, j d ∈ s)
    (hu : ∀ x, ContinuousWithinAt
      (fun y => (fr x y)⁻¹ * u y * fr x y) univ x)
    (hv : ∀ d, ContinuousWithinAt
      (fun e => (1 : G)⁻¹ * v e * fr (j d) (j e)) univ d)
    (hf : ∀ x ∈ s, ContinuousWithinAt
      (fun y => (fr x y)⁻¹ * f y) s x) :
    TorusCap.HomotopicToOne (fun d => v d * u (j d) * (v d)⁻¹) := by
  -- Gauge expressed in the frame over s.
  have hc : ContinuousOn (fun x => (f x)⁻¹ * u x * f x) s := by
    intro x hx
    have E : (fun y => (f y)⁻¹ * u y * f y) =
        (fun y => ((fr x y)⁻¹ * f y)⁻¹ * ((fr x y)⁻¹ * u y * fr x y) *
          ((fr x y)⁻¹ * f y)) := by
      funext y
      group
    rw [E]
    exact ((hf x hx).inv.mul ((hu x).mono (subset_univ _))).mul (hf x hx)

  have hn : TorusCap.HomotopicToOne (fun d => (f (j d))⁻¹ * u (j d) * f (j d)) :=
    (null_contractible hc.domRestrict).comp (hj.subtype_mk hjs)
  -- Change from that frame to the cap coordinates is continuous on D.
  let w (d : D) := v d * f (j d)
  have cw : Continuous w := by
    rw [← continuousOn_univ]
    intro d _
    have E : w = (fun e => ((1 : G)⁻¹ * v e * fr (j d) (j e)) *
        ((fr (j d) (j e))⁻¹ * f (j e))) := by
      funext e
      dsimp [w]
      group
    rw [E]
    exact (hv d).mul ((hf _ (hjs d)).comp hj.continuousWithinAt (fun _ _ => hjs _))
  -- Conjugate the nullhomotopy.
  have h := hn.map (g := fun d z => w d * z * (w d)⁻¹)
    (((cw.comp continuous_fst).mul continuous_snd).mul (cw.comp continuous_fst).inv)
    (fun d => by group)
  refine h.congr ?_
  intro d
  dsimp [w]
  group

end Topological

private theorem contraction {X : Type*} [TopologicalSpace X] (s : Set X)
    [ContractibleSpace s] :
    ∃ x₀ ∈ s, ∃ f : ℝ × X → X,
      ContinuousOn f (Icc 0 1 ×ˢ s) ∧ MapsTo f (Icc 0 1 ×ˢ s) s ∧
      (∀ x ∈ s, f (0, x) = x₀) ∧ (∀ x ∈ s, f (1, x) = x) := by
  classical
  obtain ⟨x₀, h⟩ := id_nullhomotopic s
  obtain ⟨h⟩ := h.symm
  let d : Set (ℝ × X) := Icc 0 1 ×ˢ s
  let H (z : d) : s := h (⟨z.val.1, z.property.1⟩, ⟨z.val.2, z.property.2⟩)
  have ch : Continuous H :=
    (map_continuous h).comp ((continuous_subtype_val.fst.subtype_mk _).prodMk
      (continuous_subtype_val.snd.subtype_mk _))
  let f (z : ℝ × X) := if hz : z ∈ d then (H ⟨z, hz⟩).val else x₀.val
  refine ⟨x₀.val, x₀.property, f, ?_, ?_, ?_, ?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    refine (continuous_subtype_val.comp ch).congr ?_
    intro z
    change (H z).val = f z.val
    dsimp only [f]
    rw [dite_eq_left (show z.val ∈ d from z.property)]
  · intro z hz
    dsimp only [f]
    rw [dite_eq_left (show z ∈ d from hz)]
    exact Subtype.property _
  · intro x hx
    dsimp only [f]
    rw [dite_eq_left (show (0, x) ∈ d from ⟨⟨le_rfl, zero_le_one⟩, hx⟩)]
    exact congrArg Subtype.val (h.map_zero_left ⟨x, hx⟩)
  · intro x hx
    dsimp only [f]
    rw [dite_eq_left (show (1, x) ∈ d from ⟨⟨zero_le_one, le_rfl⟩, hx⟩)]
    exact congrArg Subtype.val (h.map_one_left ⟨x, hx⟩)

private theorem exists_not_cap {E D X Y : Type*} [Nonempty Y]
    (g : Glue E D X Y) : ∃ x0, x0 ∉ range g.right := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨a, ha, ha'⟩ := exists_between (neg_lt_zero.mpr g.tube.width_pos)
  refine ⟨g.tube (a, y), ?_⟩
  have h : (a, y) ∈ g.tube.domain := by
    rw [Tube.mem_domain]
    unfold Tube.span
    rw [g.tube_side]
    exact ⟨ha, ha'.trans g.tube.width_pos⟩
  rw [g.tube_mem_right h, g.rightTube_dom]
  exact fun hb => not_le.mpr ha' hb.2

/-! Obtain the frame by bundle homotopy over contractible open set,
at regularity zero (characterized via continuity). -/

open Yamabe.Monopole

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
private theorem frame_zero {s : Set X} [ContractibleSpace s]
    (hs : IsOpen s) {B : Bundle X SpinGaugeGroup} (hB : B.Regular ⊤) :
    ∃ f, B.SmoothFrameOn 0 f s := by
  obtain ⟨x, hx, k, hk, hm, h0, h1⟩ := contraction s
  have ld : IsLocallyClosed (Icc (0:ℝ) 1 ×ˢ s) :=
    ⟨_, _, hs.preimage continuous_snd, isClosed_Icc.preimage continuous_fst, inter_comm _ _⟩
  exact Bundle.frame_contractible
    (HereditarilyLindelofSpace.isLindelof s)
    ((hB.of_le le_top).regularOn)
    ((smoothOn_zero_iff ld).mpr hk) hm hx h0 h1

variable {E D Y : Type}
variable [TopologicalSpace E] [Space E] [TopologicalSpace D] [Space D]
variable [TopologicalSpace Y] [Space Y]

variable [Nonempty Y]

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
public theorem setup_null
    {g : Glue E D X Y} {Q : BundleGluing E D X Y SO4}
    {cap : FramedBundle D Y SpinGaugeGroup} {B : Bundle X SpinGaugeGroup} {v : D → SpinGaugeGroup} {u : X → SpinGaugeGroup}
    (hs : GluingData g Q cap) (hc : ∀ x : X, ContractibleSpace ↥({x}ᶜ : Set X))
    (hB : ClosedBundle Q.whole.bundle B) (hv : IsMark g.right Q.identifyRight B v)
    (hu : B.Gauge B 0 u) :
    TorusCap.HomotopicToOne (capGauge g.right v v u) := by
  obtain ⟨x0, hx0⟩ := exists_not_cap g
  let s := ({x0}ᶜ : Set X)
  let : ContractibleSpace s := hc x0
  have os : IsOpen s := isClosed_singleton.isOpen_compl
  obtain ⟨f, hf⟩ := frame_zero os hB.regular_bundle
  apply null_raw (s := s) (f := f) B.frame hs.glue_ok.smooth_right.continuous
  · intro d h
    exact hx0 ⟨d,h⟩
  · intro x
    exact SmoothWithin.continuousWithinAt (hu.1 x)
  · intro d
    exact SmoothWithin.continuousWithinAt (hv.sm d)
  · intro x hx
    exact SmoothWithin.continuousWithinAt (hf x hx)

end Yamabe.Clutching.MarkedFillings.NullRestriction

end OAI

namespace OAI

/-!
# Gauges on final filling
-/

public section

noncomputable section
namespace Yamabe.Clutching.MarkedFillings

open Yamabe.Manifolds Yamabe.Monopole

venue X (Rn 4)

variable [CompactSpace X] [Boundaryless X]
variable {E D Y : Type}
variable [TopologicalSpace E] [Space E] [TopologicalSpace D] [Space D]
variable [TopologicalSpace Y] [Space Y]

variable [Nonempty Y]

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
/-- Any (continuous) gauge on a filling with contractible punctures
(e.g. a topological sphere) restricts trivially
up to homotopy, in any marking.

Frame off a point outside cap; nullhomotopy by contractibility of
punctured filling and path connectedness of `SpinGaugeGroup`. Transfer nullhomotopy
to cap frame by conjugation. -/
theorem GluingData.null
    {g : Glue E D X Y} {Q : BundleGluing E D X Y SO4}
    {cap : FramedBundle D Y SpinGaugeGroup} {B : Bundle X SpinGaugeGroup} {v : D → SpinGaugeGroup} {u : X → SpinGaugeGroup}
    (hs : GluingData g Q cap) (hc : ∀ x : X, ContractibleSpace ↥({x}ᶜ : Set X))
    (hB : ClosedBundle Q.whole.bundle B) (hv : IsMark g.right Q.identifyRight B v)
    (hu : B.Gauge B 0 u) :
    TorusCap.HomotopicToOne (capGauge g.right v v u) :=
  NullRestriction.setup_null hs hc hB hv hu

end Yamabe.Clutching.MarkedFillings

end

end

end OAI
