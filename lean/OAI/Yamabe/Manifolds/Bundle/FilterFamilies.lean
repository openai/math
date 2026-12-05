module
public import OAI.Yamabe.Manifolds.FilterLimit.Space
public import OAI.Yamabe.Manifolds.Bundle.LocalFrames
import OAI.Yamabe.Manifolds.Space.Local

namespace OAI

public section

namespace Yamabe.Manifolds.Bundle.ConfigConvergence

open Filter Topology Set

variable {I : Type} {l : Filter I} {X Y : Type} [TopologicalSpace X]
variable {s : Set X} {x : X} {z z' : I → X → Y} {z₀ z₀' : X → Y}

theorem extend_congrWithin (h : ∀ᶠ i in l, EqOn (z' i) (z i) s) (h₀ : EqOn z₀' z₀ s) (x : X) :
    FilterLimit.extend₂ z' z₀' =ᶠ[𝓝[Prod.snd ⁻¹' s] ((.limitPoint : FilterLimit l), x)] FilterLimit.extend₂ z z₀ := by
  have hw : ∀ᶠ p in 𝓝 (.limitPoint : FilterLimit l), EqOn (FilterLimit.extend z' z₀' p) (FilterLimit.extend z z₀ p) s :=
    FilterLimit.eventually_limitPoint.mpr ⟨h₀, h⟩
  filter_upwards [(continuous_fst.tendsto ((.limitPoint : FilterLimit l), x)).mono_left nhdsWithin_le_nhds |>.eventually hw,
    self_mem_nhdsWithin] with p hp hpm
  exact hp hpm

theorem uniformWithin {P : FilterLimit l × X → Prop}
    (hs : IsCompact s) (h : ∀ x ∈ s, ∀ᶠ z in 𝓝[Prod.snd ⁻¹' s] (.limitPoint, x), P z) :
    ∀ᶠ i in l, ∀ x ∈ s, P (.at i, x) := by
  have h' : ∀ᶠ i in l, ∀ x ∈ s, x ∈ s → P (.at i, x) :=
    FilterLimit.eventually_forall_of_isCompact (P := fun z => z.2 ∈ s → P z) hs fun x hx =>
      eventually_nhdsWithin_iff.mp (h x hx)
  exact h'.mono fun _ hi x hx => hi x hx hx

/-- Collapse bad indices to the limit point. -/
theorem exists_collapse {P : FilterLimit l → Prop} (h : ∀ᶠ p in 𝓝 .limitPoint, P p) :
    ∃ r : FilterLimit l → FilterLimit l, Continuous r ∧
      (∀ p, P (r p)) ∧ r .limitPoint = .limitPoint ∧ ∀ᶠ i in l, r (.at i) = .at i := by
  classical
  obtain ⟨h₀,h⟩ := FilterLimit.eventually_limitPoint.mp h
  let r : FilterLimit l → FilterLimit l := fun p => if P p then p else .limitPoint
  have hr₀ : r .limitPoint = .limitPoint := ite_eq_left h₀
  have hr : ∀ᶠ i in l, r (.at i) = .at i := h.mono fun _ hi => ite_eq_left hi
  refine ⟨r, ?_, ?_, hr₀, hr⟩
  · rw [FilterLimit.continuous_iff, hr₀]
    exact FilterLimit.tendsto_at.congr' (EventuallyEq.symm hr)
  · intro p
    dsimp [r]
    split <;> assumption

theorem smoothBundleMapWithin_tendsto [Space X] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    [Space G] {B C : Bundle X G} {n : ℕ∞} {f : I → X → G} {f₀ : X → G}
    (h : (B.pull (Prod.snd : FilterLimit l × X → X)).SmoothBundleMapWithin (C.pull Prod.snd)
      n (FilterLimit.extend₂ f f₀) (Prod.snd ⁻¹' s) (.limitPoint, x))
    (hx : x ∈ s) :
    Tendsto (fun i => f i x) l (𝓝 (f₀ x)) := by
  have ht : Tendsto (fun i => (.at i, x)) l
      (𝓝[Prod.snd ⁻¹' s] ((.limitPoint : FilterLimit l), x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨FilterLimit.tendsto_at.prodMk_nhds tendsto_const_nhds, .of_forall fun _ => hx⟩
  have hv : Tendsto (fun i => (C.frame x x)⁻¹ * f i x * B.frame x x) l
      (𝓝 ((C.frame x x)⁻¹ * f₀ x * B.frame x x)) :=
    without_expected_type (SmoothWithin.continuousWithinAt h).tendsto.comp ht
  simpa only [mul_inv_cancel_right, mul_inv_cancel_left] using
    (hv.mul_const (B.frame x x)⁻¹).const_mul (C.frame x x)

end Yamabe.Manifolds.Bundle.ConfigConvergence

end

end OAI
