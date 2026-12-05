module
public import OAI.Yamabe.Manifolds.Bundle.Combined
public import OAI.Yamabe.Manifolds.Bundle.StrictProjection

namespace OAI

/-! # Refitting combined structures

Given `B`, `P`, and `u` projecting to an isomorphism `B.rot → P`,
the bundle `B.fit P u` has strict projection `P`, and `u` is an
isomorphism `B → B.fit P u`.
-/

public section

namespace Yamabe.Manifolds.Bundle
open Yamabe.Monopole

variable {X Y : Type}

section
variable (B : Bundle X SpinGaugeGroup) (P : Bundle X SO4) (u : X → SpinGaugeGroup)

@[simp] theorem rotationBundle_fit : (B.fit P u).rotationBundle = P :=
  B.push_refit SpinGaugeGroup.rot SpinGaugeGroup.split P u SpinGaugeGroup.rot_split

theorem pull_fit (f : Y → X) :
    (B.fit P u).pull f = (B.pull f).fit (P.pull f) (u ∘ f) := rfl

theorem fit_rotationBundle_rebase : B.fit (B.rebase u).rotationBundle u = B.rebase u :=
  B.refit_push_rebase SpinGaugeGroup.rot SpinGaugeGroup.split u (map_one _)

theorem fit_rotationBundle_one : B.fit B.rotationBundle (fun _ => 1) = B :=
  B.refit_push SpinGaugeGroup.rot SpinGaugeGroup.split (map_one _)

end

variable [TopologicalSpace X] [Space X]
  {B : Bundle X SpinGaugeGroup} {P : Bundle X SO4} {u : X → SpinGaugeGroup}
  {n : ℕ∞} {s : Set X} {x : X}

@[aos]
theorem SmoothBundleMapWithin.fit
    (hu : B.rotationBundle.SmoothBundleMapWithin P n (SpinGaugeGroup.rot ∘ u) s x)
    (hB : B.RegularWithin n s x) (hP : P.RegularWithin n s x) :
    B.SmoothBundleMapWithin (B.fit P u) n u s x :=
  SmoothBundleMapWithin.refit (ρ := SpinGaugeGroup.rot) hu hB hP (SpinGaugeGroup.split.smooth.of_le le_top 1)

@[aos]
theorem RegularWithin.fit (hB : B.RegularWithin n s x) (hP : P.RegularWithin n s x)
    (hu : B.rotationBundle.SmoothBundleMapWithin P n (SpinGaugeGroup.rot ∘ u) s x) :
    (B.fit P u).RegularWithin n s x :=
  RegularWithin.refit (ρ := SpinGaugeGroup.rot) hB hP hu (map_one SpinGaugeGroup.split) (SpinGaugeGroup.split.smooth.of_le le_top 1)

end Yamabe.Manifolds.Bundle

end

end OAI
