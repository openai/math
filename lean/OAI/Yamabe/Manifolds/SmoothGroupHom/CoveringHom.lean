module
public import OAI.Yamabe.Winding.PathLift
public import OAI.Yamabe.Monopole.QuotientCharts
public import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothGroups

namespace OAI

/-!
Covering homomorphisms of smooth groups.
-/

public section
namespace Yamabe.Manifolds.SmoothGroupHom

open Function Filter Topology
open Monopole (SmoothCover)

variable {G H : Type*} [Group G] [TopologicalSpace G] [Space G]
  [Group H] [TopologicalSpace H] [Space H]

/-- Criterion at the identity for a smooth covering. -/
structure IsCover (p : G →G H) : Prop where
  surj : Surjective p
  loc : ∃ g : H → G, SmoothAt ⊤ g 1 ∧ (∀ᶠ x in 𝓝 1, g (p x) = x) ∧ ∀ᶠ y in 𝓝 1, p (g y) = y

namespace IsCover

variable {p : G →G H}

theorem of_smoothCover (h : SmoothCover p) : p.IsCover :=
  ⟨h.surjective, by simpa using h.inverse 1⟩

variable [SmoothGroup G] [SmoothGroup H] (hp : p.IsCover)
include hp

theorem smoothCover : SmoothCover p := by
  refine ⟨p.smooth, hp.surj, fun a => ?_⟩
  obtain ⟨g, hg, l, r⟩ := hp.loc
  refine ⟨fun b => a * g ((p a)⁻¹ * b),
    smoothAt_const.gmul (hg.comp_of_eq (smoothAt_const.gmul smoothAt_id) (inv_mul_cancel _)), ?_, ?_⟩
  · have t : Tendsto (fun x => a⁻¹ * x) (𝓝 a) (𝓝 1) := by
      rw [← inv_mul_cancel a]; exact continuousAt_const.mul continuousAt_id
    filter_upwards [t.eventually l] with x hx
    rw [← map_inv, ← map_mul, hx, mul_inv_cancel_left]
  · have t : Tendsto (fun y => (p a)⁻¹ * y) (𝓝 (p a)) (𝓝 1) := by
      rw [← inv_mul_cancel (p a)]; exact continuousAt_const.mul continuousAt_id
    filter_upwards [t.eventually r] with y hy
    rw [map_mul, hy, mul_inv_cancel_left]

theorem comp {F : Type*} [Group F] [TopologicalSpace F] [Space F] [SmoothGroup F]
    {q : F →G G} (hq : q.IsCover) : (p.comp q).IsCover :=
  of_smoothCover (hp.smoothCover.comp hq.smoothCover)

theorem cover : Winding.CoveringHom p.toMonoidHom := by
  obtain ⟨_, hg, l, r⟩ := hp.loc
  exact Winding.CoveringHom.of_local_inverse p.continuous hp.surj hg.continuousAt l r

theorem isCoveringMap : IsCoveringMap p := hp.cover.covering

variable {X : Type*} [TopologicalSpace X] [Space X] {n : ℕ∞}
  {f : X → G} {x : X} {s : Set X}

theorem smoothWithin_iff (cf : ContinuousWithinAt f s x) :
    SmoothWithin n (p ∘ f) s x ↔ SmoothWithin n f s x :=
  ⟨hp.smoothCover.sw cf, fun h => (p.smooth.of_le le_top).comp_smoothWithin h⟩

theorem smoothAt_iff (cf : ContinuousAt f x) :
    SmoothAt n (p ∘ f) x ↔ SmoothAt n f x :=
  hp.smoothWithin_iff cf.continuousWithinAt

theorem smoothOn_iff (cf : ContinuousOn f s) :
    SmoothOn n (p ∘ f) s ↔ SmoothOn n f s :=
  ⟨fun h y hy => (hp.smoothWithin_iff (cf y hy)).mp (h y hy), (p.smooth.of_le le_top).comp_smoothOn⟩

theorem smooth_iff (cf : Continuous f) :
    Smooth n (p ∘ f) ↔ Smooth n f :=
  ⟨fun h y => (hp.smoothAt_iff cf.continuousAt).mp (h y), (p.smooth.of_le le_top).comp⟩

variable {g : X → H}

theorem lift_ok [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hg : Smooth n g) {b : G} (e : p b = g x) :
    Smooth n (Winding.lift p g x b) ∧ Winding.lift p g x b x = b ∧
      ∀ y, p (Winding.lift p g x b y) = g y := by
  obtain ⟨c, a, w⟩ := hp.cover.lift_ok hg.continuous e
  have eq : p ∘ Winding.lift p g x b = g := funext w
  exact ⟨(hp.smooth_iff c).mp (eq.symm ▸ hg), a, w⟩

theorem exists_lift [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hg : Smooth n g) :
    ∃ f : X → G, Smooth n f ∧ ∀ x, p (f x) = g x := by
  obtain ⟨f, cf, w⟩ := hp.cover.exists_lift hg.continuous
  have eq : p ∘ f = g := funext w
  exact ⟨f, (hp.smooth_iff cf).mp (eq.symm ▸ hg), w⟩

theorem exists_lift_on [SimplyConnectedSpace s] [LocallyPathConnectedSpace s]
    (hg : SmoothOn n g s) :
    ∃ f : X → G, SmoothOn n f s ∧ ∀ x, p (f x) = g x := by
  classical
  obtain ⟨k, ck, w⟩ := hp.cover.exists_lift (continuousOn_iff_continuous_domRestrict.mp hg.continuousOn)
  choose σ hσ using hp.surj
  let f (x) := if h : x ∈ s then k ⟨x,h⟩ else σ (g x)
  have eq : p ∘ f = g := by
    funext x
    dsimp [f]
    split
    · exact w _
    · exact hσ _
  have cf : ContinuousOn f s := by
    rwa [continuousOn_iff_continuous_domRestrict, show s.domRestrict f = k by ext x; simp [f]]
  exact ⟨f, (hp.smoothOn_iff cf).mp (eq.symm ▸ hg), congrFun eq⟩

end IsCover
end Yamabe.Manifolds.SmoothGroupHom

end

end OAI
