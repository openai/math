module
public import OAI.Yamabe.Monopole.HopfLift
public import OAI.Yamabe.Monopole.GaugeCoverSmooth

namespace OAI

public section
namespace Yamabe.Clutching
open Monopole Manifolds
open scoped unitInterval

/-- Clutch normal form for the effective group. -/
theorem hopf_smooth_gau {k} (f : Sp1 → GaugeGroup) (sf : Smooth k f) :
    ∃ (n : Fin 3 → ℤ) (h : ℝ × Sp1 → GaugeGroup),
      Smooth k h ∧ (∀ t ≤ 0, ∀ x, h (t,x) = f x) ∧
      ∀ t ≥ 1, ∀ x, h (t,x) = GaugeGroup.proj (CoveringGaugeGroup.mk (fun i => x ^ (-(n i))) 1) := by
  obtain ⟨m, h, sh, l, r⟩ := UniversalGaugeCover.hopf_quot UniversalGaugeCover.cover f sf
  refine ⟨fun i => -(m i), h, sh, l, fun t ht x => ?_⟩
  rw [r t ht x, UniversalGaugeCover.toGau_apply, UniversalGaugeCover.toLift_apply, UniversalGaugeCover.toLift0_apply]
  simp

theorem smooth_homotopy_gau {k} {f g : Sp1 → GaugeGroup}
    (sf : Smooth k f) (sg : Smooth k g)
    {H : I × Sp1 → GaugeGroup} (c : Continuous H)
    (h₀ : ∀ x, H (0,x) = f x) (h₁ : ∀ x, H (1,x) = g x) :
    ∃ h : ℝ × Sp1 → GaugeGroup, Smooth k h ∧ (∀ t ≤ 0, ∀ x, h (t,x) = f x) ∧
      ∀ t ≥ 1, ∀ x, h (t,x) = g x :=
  UniversalGaugeCover.smooth_homotopy_quot UniversalGaugeCover.cover sf sg c h₀ h₁

end Yamabe.Clutching

end

end OAI
