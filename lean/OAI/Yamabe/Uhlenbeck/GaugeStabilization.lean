module

public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Manifolds.SmoothBumps
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Bundle.Rigidity
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.FilterLimit.Space
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Bundle.ConnectionSlice

namespace OAI

/-! # Gauge stabilization in smooth families -/

public section

set_option maxSynthPendingDepth 8

open Set Filter Topology

namespace Yamabe.Uhlenbeck.Compactness

open Manifolds Monopole
open scoped Yamabe.NormedInstances

variable {X T : Type} [TopologicalSpace X] [Space X] [TopologicalSpace T]
  [HasSmoothBumps ⊤ X] {K L : Set X} {R : Bundle X SO4}

section
variable [Space T] {t₀ : T} {B : Bundle (T × X) SpinGaugeGroup}

theorem stable_rel {v : T × X → SpinGaugeGroup}
    (hK : IsCompact K)
    (hB : ∀ x ∈ K, B.RegularAt ⊤ (t₀, x))
    (hproj : B.rotationBundle = R.pull Prod.snd)
    (hL : IsClosed L)
    (hv : ∀ x ∈ K ∩ L, B.SmoothBundleMapAt ((B.pull (Prod.mk t₀)).pull Prod.snd) ⊤ v (t₀, x))
    (hv₀ : ∀ x, v (t₀, x) = 1)
    (hvρ : ∀ p, SpinGaugeGroup.rot (v p) = 1) :
    ∃ u : T × X → SpinGaugeGroup,
      (∀ x ∈ K, B.SmoothBundleMapAt ((B.pull (Prod.mk t₀)).pull Prod.snd) ⊤ u (t₀, x)) ∧
      (∀ x, u (t₀, x) = 1) ∧
      (∀ p, SpinGaugeGroup.rot (u p) = 1) ∧
      ∀ x ∈ L, ∀ᶠ y in 𝓝 x, ∀ t, u (t, y) = v (t, y) :=
  Bundle.stable_over_rel (ρ := SpinGaugeGroup.rot) hK hB hproj hL hv hv₀ hvρ

theorem stable
    (hK : IsCompact K)
    (hB : ∀ x ∈ K, B.RegularAt ⊤ (t₀, x))
    (hproj : B.rotationBundle = R.pull Prod.snd) :
    ∃ u : T × X → SpinGaugeGroup,
      (∀ x ∈ K, B.SmoothBundleMapAt ((B.pull (Prod.mk t₀)).pull Prod.snd) ⊤ u (t₀, x)) ∧
      (∀ x, u (t₀, x) = 1) ∧
      ∀ p, SpinGaugeGroup.rot (u p) = 1 :=
  Bundle.stable_over (ρ := SpinGaugeGroup.rot) hK hB hproj

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Model X E] [RegularModel X ⊤]
  {t₀ : Param T} {B : Bundle (Param T × X) SpinGaugeGroup} {z : Configuration (Param T × X)}
  {B₁ : Bundle X SpinGaugeGroup} {u : X → SpinGaugeGroup}

omit [FiniteDimensional ℝ E] in
theorem stable_configuration
    (hK : IsCompact K)
    (hB : ∀ x ∈ K, B.RegularAt ⊤ (t₀, x))
    (hrot : B.rotationBundle = R.pull Prod.snd)
    (hz : ∀ x ∈ K, B.SmoothConfigAt ⊤ z (t₀, x))
    (hB₁ : ∀ x ∈ K, B₁.RegularAt ⊤ x)
    (hu : ∀ x ∈ K, (B.pull (Prod.mk t₀)).SmoothBundleMapAt B₁ ⊤ u x)
    (hur : ∀ x, SpinGaugeGroup.rot (u x) = 1) :
    ∃ V U, IsOpen V ∧ t₀ ∈ V ∧ IsOpen U ∧ K ⊆ U ∧
    ∃ v : Param T → X → SpinGaugeGroup, v t₀ = u ∧ (∀ t x, SpinGaugeGroup.rot (v t x) = 1) ∧
      (∀ t ∈ V, (B.pull (Prod.mk t)).SmoothBundleMapOn B₁ ⊤ (v t) U) ∧
      (B₁.pull Prod.snd).SmoothConfigOn ⊤
        (fun p => (B.pull (Prod.mk p.1)).act B₁ (v p.1) (z ∘ Prod.mk p.1) p.2)
        (V ×ˢ U) := by
  obtain ⟨k, hk, hk₀, hkr⟩ := stable hK hB hrot
  let b (p : Param T × X) := u p.2 * k p
  let C := B₁.pull (Prod.snd : Param T × X → X)
  let z' : Configuration (Param T × X) := B.act C b z

  -- Compose the stabilization with the given iso; joint gauge change.
  have good (x : X) (hx : x ∈ K) :
      ∀ᶠ p in 𝓝 (t₀, x), B.SmoothBundleMapAt C ⊤ b p ∧ C.SmoothConfigAt ⊤ z' p := by
    have hs : SmoothAt ⊤ Prod.snd (t₀, x) := smoothAt_id.snd
    have hb : B.SmoothBundleMapAt C ⊤ b (t₀, x) :=
      ((hu x hx).pull (a := Prod.snd) (y := (t₀, x)) hs).mul (hk x hx)
    have gc : C.RegularAt ⊤ (t₀, x) :=
      (hB₁ x hx).pull (a := Prod.snd) (y := (t₀, x)) hs
    have gz : C.SmoothConfigAt ⊤ z' (t₀, x) :=
      (hz x hx).act (hB x hx) gc hb
    exact (hb.eventually (hB x hx) gc).and (gz.eventually gc)

  -- Restrict to tube and pass to slices.
  obtain ⟨U, hU, hKU, ht⟩ := FilterLimit.exists_eventually_forall_of_isCompact hK good
  obtain ⟨V, hgood, hV, htv⟩ := mem_nhds_iff.mp ht
  have op := hV.prod hU
  refine ⟨V, U, hV, htv, hU, hKU, fun t x => b (t, x), ?_, ?_, ?_, ?_⟩
  · funext x
    simp [b, hk₀]
  · intro t x
    simp [b, hur, hkr]
  · intro t tv x xu
    have hs : SmoothAt ⊤ (Prod.mk t) x := smoothAt_const.prodMk smoothAt_id
    exact ((hgood tv x xu).1.pull hs).smoothBundleMapWithin
  · have hz' : C.SmoothConfigOn ⊤ z' (V ×ˢ U) := by
      intro p hp
      exact (Bundle.smoothConfigWithin_iff_smoothConfigAt (op.mem_nhds hp)).mpr (hgood hp.1 p.2 hp.2).2
    have e (t) (x) : z' (t, x) =
        (B.pull (Prod.mk t)).act B₁ (fun y => b (t, y)) (z ∘ Prod.mk t) x :=
      Prod.ext (B.adjointGaugeBundle.gauge_slice C.adjointGaugeBundle (SpinGaugeGroup.adj ∘ b) z.A t x) rfl
    simpa only [show z' = _ from funext (fun p => e p.1 p.2)] using hz'

end Yamabe.Uhlenbeck.Compactness

end
end OAI
