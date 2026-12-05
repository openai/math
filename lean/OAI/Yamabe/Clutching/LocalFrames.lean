module

public import OAI.Yamabe.Manifolds.Bundle.Basic
public import OAI.Yamabe.Manifolds.SmoothBumps
import OAI.Yamabe.Manifolds.Smooth.Operations

namespace OAI

set_option autoImplicit false

/-! Clutch transitions up to smooth homotopy.
No goodness of the bundles needed here.
-/

@[expose] public section
noncomputable section

namespace Yamabe.Clutching.Classification

open Manifolds
open Set Filter Topology

variable {X G : Type} [TopologicalSpace X] [Space X]
variable [Group G] [TopologicalSpace G] [Space G]

def HasTransition (P : Bundle X G) (s t : Set X) (u : X → G) : Prop :=
  ∃ a b, P.SmoothFrameOn ⊤ a s ∧ P.SmoothFrameOn ⊤ b t ∧ ∀ x ∈ s ∩ t, a x = b x * u x

variable {P Q : Bundle X G} {s t : Set X} {u v : X → G}

namespace HasTransition

theorem push {G' : Type} [Group G'] [TopologicalSpace G'] [Space G']
    (h : HasTransition P s t u) (ρ : G →G G') : HasTransition (P.push ρ) s t (ρ ∘ u) := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  refine ⟨_, _, ha.push ρ, hb.push ρ, ?_⟩
  intro x hx
  simp only [Function.comp_apply, hab x hx, map_mul]

variable [SmoothGroup G]

theorem so (h : HasTransition P s t u) : SmoothOn ⊤ u (s ∩ t) := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  refine ((hb.mono inter_subset_right).inv_mul (ha.mono inter_subset_left)).congr ?_
  intro x hx
  rw [hab x hx, inv_mul_cancel_left]

/-- Same transition gives isomorphic bundles. -/
theorem iso (h : HasTransition P s t u) (h' : HasTransition Q s t u)
    (hs : IsOpen s) (ht : IsOpen t) (hc : s ∪ t = univ) :
    ∃ g, P.SmoothBundleMap Q ⊤ g := by
  classical
  obtain ⟨a, b, ha, hb, hab⟩ := h
  obtain ⟨a', b', ha', hb', hab'⟩ := h'
  let g (x : X) := if x ∈ s then a' x * (a x)⁻¹ else b' x * (b x)⁻¹
  refine ⟨g, ?_⟩
  intro x
  rcases (show x ∈ s ∪ t from hc.symm ▸ mem_univ _) with hx|hx
  · exact ((ha'.mul_inv ha).congr (fun _ hy => ite_eq_left hy)).smoothBundleMapAt (hs.mem_nhds hx)
  refine ((hb'.mul_inv hb).congr ?_).smoothBundleMapAt (ht.mem_nhds hx)
  intro y hy
  by_cases hy' : y ∈ s
  · simp only [g, ite_eq_left hy', hab' y ⟨hy', hy⟩, hab y ⟨hy', hy⟩, mul_inv_rev,
      mul_assoc, mul_inv_cancel_left]
  · exact ite_eq_right hy'

/-- Adjust frames to match target transition, given only the homotopy
sampled at a cutoff time. -/
private theorem adjustCore (h : HasTransition P s t u)
    (hs : IsOpen s) (ht : IsOpen t)
    (hv : SmoothOn ⊤ v (s ∩ t)) {w : X → G} (hw : SmoothOn ⊤ w (s ∩ t))
    (hl : ∀ x ∉ t, ∀ᶠ y in 𝓝 x, y ∈ s ∩ t → w y = u y)
    (hr : ∀ x ∉ s, ∀ᶠ y in 𝓝 x, y ∈ s ∩ t → w y = v y) :
    HasTransition P s t v := by
  classical
  obtain ⟨a, b, ha, hb, hab⟩ := h
  let a' (x) := if x ∈ t then b x * w x else a x
  let b' (x) := if x ∈ s then a' x * (v x)⁻¹ else b x
  have ha'i : P.SmoothFrameOn ⊤ a' (s ∩ t) :=
    ((hb.mono inter_subset_right).mul hw).congr fun _ hy => ite_eq_left hy.2
  have hb'i : P.SmoothFrameOn ⊤ b' (s ∩ t) :=
    (ha'i.mul hv.ginv).congr fun _ hy => ite_eq_left hy.1
  refine ⟨a', b', ?_, ?_, ?_⟩
  · intro x hx
    by_cases hx' : x ∈ t
    · exact (ha'i.smoothFrameAt ((hs.inter ht).mem_nhds ⟨hx, hx'⟩)).smoothFrameWithin
    refine ((ha.smoothFrameAt (hs.mem_nhds hx)).congr_of_eventuallyEq ?_).smoothFrameWithin
    filter_upwards [hl x hx', hs.mem_nhds hx] with y hwy hy
    by_cases hy' : y ∈ t
    · simp only [a', ite_eq_left hy', hwy ⟨hy, hy'⟩, hab y ⟨hy, hy'⟩]
    · exact ite_eq_right hy'
  · intro x hx
    by_cases hx' : x ∈ s
    · exact (hb'i.smoothFrameAt ((hs.inter ht).mem_nhds ⟨hx', hx⟩)).smoothFrameWithin
    refine ((hb.smoothFrameAt (ht.mem_nhds hx)).congr_of_eventuallyEq ?_).smoothFrameWithin
    filter_upwards [hr x hx', ht.mem_nhds hx] with y hwy hy
    by_cases hy' : y ∈ s
    · simp only [b', ite_eq_left hy', a', ite_eq_left hy, hwy ⟨hy', hy⟩, mul_assoc,
        mul_inv_cancel, mul_one]
    · exact ite_eq_right hy'
  · intro x hx
    simp only [b', ite_eq_left hx.1, mul_assoc, inv_mul_cancel, mul_one]

/-- Adjust transition by a smooth homotopy. -/
theorem adjust [T1Space X] [HasSmoothBumps ⊤ X] {p : X} (h : HasTransition P s {p}ᶜ u)
    (hs : IsOpen s) (hp : p ∈ s)
    {H : ℝ × X → G} (hH : SmoothOn ⊤ H (Icc 0 1 ×ˢ (s ∩ {p}ᶜ)))
    (h₀ : ∀ x ∈ s ∩ {p}ᶜ, H (0,x) = u x)
    (h₁ : ∀ x ∈ s ∩ {p}ᶜ, H (1,x) = v x) :
    HasTransition P s {p}ᶜ v := by
  obtain ⟨f, hf, hfsub, hfp, hfr⟩ := HasSmoothBumps.bump (n := ⊤) (hs.mem_nhds hp)
  refine adjustCore (w := fun x => H (1 - f x, x))
    h hs isOpen_compl_singleton ?_ ?_ ?_ ?_
  · have hv : SmoothOn ⊤ (fun x => H (1,x)) (s ∩ {p}ᶜ) :=
      hH.comp (smoothOn_const.prodMk smoothOn_id) (fun _ hx => ⟨right_mem_Icc.mpr zero_le_one, hx⟩)
    exact hv.congr fun x hx => (h₁ x hx).symm
  · exact hH.comp ((smoothOn_const.sub hf.smoothOn).prodMk smoothOn_id) fun x hx =>
      ⟨⟨sub_nonneg.mpr (hfr x).2, sub_le_self _ (hfr x).1⟩, hx⟩
  · intro x hx
    obtain rfl : x = p := not_not.mp hx
    filter_upwards [hfp] with y hy hy'
    rw [hy, sub_self]
    exact h₀ y hy'
  · intro x hx
    have he := notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport f from
      fun hi => hx (hfsub hi))
    filter_upwards [he] with y hy hy'
    rw [show f y = 0 from hy, sub_zero]
    exact h₁ y hy'

end HasTransition

/-- Obtain some transition from any frames. -/
theorem start (h : ∃ a, P.SmoothFrameOn ⊤ a s) (h' : ∃ b, P.SmoothFrameOn ⊤ b t) :
    ∃ u, HasTransition P s t u := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  exact ⟨(fun x => (b x)⁻¹ * a x), a, b, ha, hb, fun _ _ => (mul_inv_cancel_left _ _).symm⟩

end Yamabe.Clutching.Classification

end

end

end OAI
