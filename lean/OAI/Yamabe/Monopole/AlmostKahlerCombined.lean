module

public import OAI.Yamabe.Monopole.AlmostKahlerFrames
public import OAI.Yamabe.Monopole.ChiralAction
public import OAI.Yamabe.Monopole.SpinorLift
import OAI.Yamabe.Monopole.AlmostKahlerAdapted
import OAI.Yamabe.Manifolds.Bundle.Basic

namespace OAI

/-! Combined frames. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section
namespace Yamabe.Monopole.TwistedAlmostKahler
open Manifolds
open Filter Topology
open scoped Yamabe.NormedInstances

section Point

open scoped ComplexConjugate

/-- Across an overlap, phase-modified gauge action or its quaternionic conjugate. -/
theorem Regular.transition {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : TwistedAlmostKahler E} {θ : E →L[ℝ] E4} (h : Regular a θ)
    {r s : SpinGaugeGroup} (hr : Adapted a θ (SpinGaugeGroup.rot r)) (hs : Adapted a θ (SpinGaugeGroup.rot s)) :
    let f := inFrame θ (SpinGaugeGroup.rot r)
    let g := inFrame θ (SpinGaugeGroup.rot s)
    ∃ (z : Circle) (k : CoveringGaugeGroup),
      (omega g = omega f ∧ beta g = (conj (z : ℂ) ^ 2) • beta f ∧
        ∀ v, SpinGaugeGroup.pos (s⁻¹ * r) v = (z : ℂ) • Spinor.gaugeLift k v) ∨
      (omega g = -omega f ∧ beta g = (conj (z : ℂ) ^ 2) • bar (beta f) ∧
        ∀ v, SpinGaugeGroup.pos (s⁻¹ * r) v = (z : ℂ) • Spinor.gaugeLift k (Spinor.j v)) := by
  obtain ⟨⟨t, g⟩, ht⟩ := SpinGaugeGroup.proj_surjective (s⁻¹ * r)
  obtain ⟨k, rfl⟩ := GaugeGroup.proj_surjective g
  have hrot : Spin4.coverHom t = (SpinGaugeGroup.rot s)⁻¹ * SpinGaugeGroup.rot r := by
    rw [← map_inv, ← map_mul, ← ht, SpinGaugeGroup.rot_proj]
    rfl
  dsimp only
  rw [inFrame_transition θ (SpinGaugeGroup.rot r) (SpinGaugeGroup.rot s), ← hrot, ← ht]
  rcases (Sp1.pin2_iff _).mp ((h.adapted_iff hr t hrot).mp hs) with ⟨z,hz⟩|⟨z,hz⟩
  · obtain ⟨ho,hb⟩ := rotate_diag (inFrame θ (SpinGaugeGroup.rot r)) t z hz
    refine ⟨z,k, .inl ⟨ho,hb, ?_⟩⟩
    simp only [SpinGaugeGroup.pos_proj_apply, Spinor.gauge_proj, hz, Spinor.spin_diag, implies_true]
  · obtain ⟨ho,hb⟩ := rotate_conj (inFrame θ (SpinGaugeGroup.rot r)) t z hz
    refine ⟨z,k, .inr ⟨ho,hb, ?_⟩⟩
    have comp (a b : Spinor ≃L[ℝ] Spinor) (v) : (a * b) v = a (b v) := rfl
    simp only [SpinGaugeGroup.pos_proj_apply, Spinor.gauge_proj, hz, map_mul,
      comp, Spinor.spin_diag, Spinor.spin_j, Spinor.gaugeLift_j,
      implies_true]

end Point

private theorem lift_frame {X : Type} [TopologicalSpace X] [Space X]
    {B : Bundle X SpinGaugeGroup} {x : X} {r : X → SO4}
    (hr : (B.push SpinGaugeGroup.rot).SmoothFrameAt ⊤ r x) :
    ∃ f, B.SmoothFrameAt ⊤ f x ∧ ∀ y, SpinGaugeGroup.rot (f y) = r y := by
  have h : B.SmoothFrameAt ⊤ (B.frame x) x := Bundle.smoothFrameAt_frame
  refine ⟨fun y => B.frame x y * SpinGaugeGroup.split ((SpinGaugeGroup.rot (B.frame x y))⁻¹ * r y), ?_, by simp⟩
  exact h.mul (SpinGaugeGroup.split.smooth.comp_smoothAt ((h.push SpinGaugeGroup.rot).inv_mul hr))

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
    {x : X}
variable {B : Bundle X SpinGaugeGroup}

section Static
variable {a : X → TwistedAlmostKahler E} {e : Solder X E4} {α : Form X ℝ 1}
    {θ : Solder X E4}

omit [FiniteDimensional ℝ E] in
theorem Presents.comb_frame (h : Presents θ.orient θ.metric a e α x)
    (hB : B.RegularAt ⊤ x) (hθ : (B.push SpinGaugeGroup.rot).SmoothSolderAt ⊤ θ x) :
    ∃ r : X → SpinGaugeGroup, B.SmoothFrameAt ⊤ r x ∧
      ∀ᶠ y in 𝓝 x, inFrame (θ y) (SpinGaugeGroup.rot (r y)) = e y := by
  obtain ⟨r,hr,he⟩ := h.frame (hB.push SpinGaugeGroup.rot) hθ
  obtain ⟨f,hf,hfr⟩ := lift_frame hr
  exact ⟨f,hf, by simpa only [hfr]⟩

end Static

variable {S : Type} [TopologicalSpace S] [Space S] {s : S}
variable {o : Orientation X} {a : S → X → TwistedAlmostKahler E}
    {e : S → Solder X E4} {α : S → Form X ℝ 1}
    {θ : S → Solder X E4}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem FramePresentation.comb_frame (h : FramePresentation o (fun t => (θ t).metric) a e α s x)
    (ho : ∀ᶠ z in 𝓝 (s, x), o z.2 = (θ z.1).orient z.2)
    (hB : B.RegularAt ⊤ x) (hθ : (B.push SpinGaugeGroup.rot).SolderFamilyAt ⊤ θ s x) :
    ∃ r : S × X → SpinGaugeGroup, (B.pull Prod.snd).SmoothFrameAt ⊤ r (s, x) ∧
      ∀ᶠ z in 𝓝 (s, x), inFrame (θ z.1 z.2) (SpinGaugeGroup.rot (r z)) = e z.1 z.2 := by
  obtain ⟨r,hr,he⟩ := h.frame ho (hB.push SpinGaugeGroup.rot) hθ
  obtain ⟨f,hf,hfr⟩ := lift_frame (B := B.pull Prod.snd) hr
  exact ⟨f,hf, by simpa only [hfr]⟩

end Yamabe.Monopole.TwistedAlmostKahler

end
end OAI
