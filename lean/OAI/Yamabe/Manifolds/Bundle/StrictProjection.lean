module
public import OAI.Yamabe.Manifolds.SmoothVariants
public import OAI.Yamabe.Manifolds.Bundle.FrameAdjustment
public import OAI.Yamabe.Manifolds.Bundle.Basic

namespace OAI

/-!
# Preservation of regularity under frame adjustment

The adjusted bundle projects to the prescribed bundle and remains isomorphic
to the original one. We also prove local versions of both statements.
-/

public section

open Filter Topology

namespace Yamabe.Manifolds.Bundle
variable {X Y G H : Type*} [Group G] [Group H]

section algebra

variable (B : Bundle X G) (ρ : G → H) (σ : H → G) (P : Bundle X H) (u : X → G)

theorem frame_refit (x y : X) :
    (B.refit ρ σ P u).frame x y =
      let g := (B.rebase u).frame x y
      g * σ ((ρ g)⁻¹ * P.frame x y) := rfl

theorem pull_refit (f : Y → X) :
    (B.refit ρ σ P u).pull f =
      (B.pull f).refit ρ σ (P.pull f) (u ∘ f) := rfl

theorem refit_push_rebase (hσ : σ 1 = 1) :
    B.refit ρ σ ((B.rebase u).push ρ) u = B.rebase u := by
  ext
  simp [frame_refit, hσ]

theorem refit_push (hσ : σ 1 = 1) :
    B.refit ρ σ (B.push ρ) (fun _ => 1) = B := by
  simpa only [rebase_one] using B.refit_push_rebase ρ σ (fun _ => 1) hσ

end algebra

variable [TopologicalSpace G] [Space G] [SmoothGroup G]
  [TopologicalSpace H] [Space H] [SmoothGroup H]

omit [SmoothGroup G] [SmoothGroup H] in
theorem push_refit (B : Bundle X G) (ρ : G →G H) (σ : H → G) (P : Bundle X H) (u : X → G)
    (hs : ∀ h, ρ (σ h) = h) : (B.refit ρ σ P u).push ρ = P := by
  ext
  simp [frame_refit, hs, mul_assoc]

variable [TopologicalSpace X] [Space X]
  {B : Bundle X G} {ρ : G →G H} {σ : H → G} {P : Bundle X H} {u : X → G}
  {n : ℕ∞} {s : Set X} {x : X}

@[aos]
theorem SmoothBundleMapWithin.refit (hu : (B.push ρ).SmoothBundleMapWithin P n (ρ ∘ u) s x)
    (hB : B.RegularWithin n s x) (hP : P.RegularWithin n s x) (hs : SmoothAt n σ 1) :
    B.SmoothBundleMapWithin (B.refit ρ σ P u) n u s x := by
  -- Discrepancy of projected frames. This is smooth and equal to 1 at x.
  let δ := fun y => (ρ ((B.rebase u).frame x y))⁻¹ * P.frame x y
  have hx : δ x = 1 := by simp [δ, hB.self, hP.self]
  have hd : SmoothWithin n δ s x := by
    have h : SmoothWithin n (fun _ => ρ (u x)) s x := smoothWithin_const
    simpa [δ, mul_assoc] using h.gmul hu.smoothWithin.ginv
  have hk : SmoothWithin n (σ ∘ δ) s x := (show SmoothAt n σ (δ x) by rw [hx]; exact hs).comp_smoothWithin hd
  -- Therefore the correction to frames is smooth.
  have h : SmoothWithin n (fun _ => u x) s x := smoothWithin_const
  unfold SmoothBundleMapWithin
  simpa [frame_refit, mul_assoc, δ] using hk.ginv.gmul h

@[aos]
theorem RegularWithin.refit (hB : B.RegularWithin n s x) (hP : P.RegularWithin n s x)
    (hu : (B.push ρ).SmoothBundleMapWithin P n (ρ ∘ u) s x)
    (hσ : σ 1 = 1) (hs : SmoothAt n σ 1) :
    (B.refit ρ σ P u).RegularWithin n s x := by
  apply hB.transport (f := u)
  · filter_upwards [hu.eventually_insert (hB.push ρ) hP,
      hB.eventually_insert, hP.eventually_insert] with y hy hBy hPy
    exact hy.refit hBy hPy hs
  · filter_upwards [hB.eventually_self_insert, hP.eventually_self_insert] with y hBy hPy
    simp [frame_refit, hBy, hPy, hσ]

end Yamabe.Manifolds.Bundle

end

end OAI
