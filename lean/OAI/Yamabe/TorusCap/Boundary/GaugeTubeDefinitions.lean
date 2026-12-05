module

public import OAI.Yamabe.Manifolds.FramedBundle.Collar
public import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothHom
import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothGroups
import Mathlib.Tactic.Group

namespace OAI

/-!
# Bundle isomorphisms in tube coordinates

Raw frame formulas and smoothness equivalence. A map between bundles on
the whole manifold restricts to a map on the cylinder in the provided tube
frames. Smoothness of this restriction as an ordinary function is equivalent
(at points of the tube) to smoothness as a bundle map.
-/

public section
noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar
open Yamabe.Manifolds

variable {X Y G : Type*} [Group G]
variable (t : Tube X Y) (B C : FramedBundle X Y G)

/-- Bundle map `B → C` on ambient space, expressed on cylinder in tube frames. -/
@[expose]
def cutH (g : X → G) (z : ℝ × Y) : G :=
  (C.frame z)⁻¹ * g (t z) * B.frame z

/-- Bundle map on cylinder, transported back to ambient space (meaningful in tube). -/
@[expose]
def uncutH (k : ℝ × Y → G) (x : X) : G :=
  C.frame (t.inv x) * k (t.inv x) * (B.frame (t.inv x))⁻¹

lemma cutH_uncutH (k) {z} (hz : z ∈ t.domain) :
    cutH t B C (uncutH t B C k) z = k z := by
  unfold cutH uncutH
  rw [t.left_inv hz]
  group

lemma uncutH_cutH (g) {x} (hx : x ∈ t.range) :
    uncutH t B C (cutH t B C g) x = g x := by
  obtain ⟨z,hz,rfl⟩ := hx
  unfold uncutH cutH
  rw [t.left_inv hz]
  group

variable {t B C}
variable [TopologicalSpace X] [Space X] [TopologicalSpace Y] [Space Y]

/-- Transport of ordinary pointwise smoothness across the tube chart. -/
private lemma lift_smoothWithinAt {Z : Type*} [TopologicalSpace Z] [Space Z]
    (ht : t.Regular) (n : ℕ∞) (f : X → Z) {z} (hz : z ∈ t.domain) :
    SmoothWithin n (f ∘ t) t.domain z ↔ SmoothAt n f (t z) := by
  constructor
  · intro h
    have hr : t z ∈ t.range := ⟨_,hz,rfl⟩
    have hmap : Set.MapsTo t.inv t.range t.domain := by
      rintro _ ⟨w,hw,rfl⟩
      rwa [t.left_inv hw]
    have hs := h.comp_of_eq ((ht.smoothOn_inv _ hr).of_le le_top) hmap (t.left_inv hz)
    exact (hs.congr_of_mem (by
      rintro _ ⟨w,hw,rfl⟩
      simp only [Function.comp_apply,t.left_inv hw]) hr).smoothAt (by simpa using ht.nhds hr)
  · intro h
    exact h.comp_smoothWithin ((ht.smoothOn _ hz).of_le le_top)

variable [TopologicalSpace G] [Space G] [SmoothGroup G]
variable (ht : t.Regular) (hB : B.Compatible t) (hC : C.Compatible t)
include ht hB hC

lemma smoothWithinAt_cutH_iff (n) (g) {z} (hz : z ∈ t.domain) :
    SmoothWithin n (cutH t B C g) t.domain z ↔ B.bundle.SmoothBundleMapAt C.bundle n g (t z) := by
  change _ ↔ SmoothAt n
    (fun y => (C.bundle.frame (t z) y)⁻¹ * g y * B.bundle.frame (t z) y) (t z)
  rw [← lift_smoothWithinAt ht n _ hz]

  have h1 : SmoothWithin n (fun w => (B.bundle.frame (t z) (t w))⁻¹ * B.frame w) t.domain z :=
    SmoothWithin.of_le (hB.smooth_frame _ hz) le_top
  have h2 : SmoothWithin n (fun w => (C.bundle.frame (t z) (t w))⁻¹ * C.frame w) t.domain z :=
    SmoothWithin.of_le (hC.smooth_frame _ hz) le_top
  constructor
  · intro h
    refine ((h2.gmul h).gmul h1.ginv).congr_of_mem (fun w _ => ?_) hz
    simp only [Function.comp_apply, cutH]
    group
  · intro h
    refine ((h2.ginv.gmul h).gmul h1).congr_of_mem (fun w _ => ?_) hz
    simp only [Function.comp_apply, cutH]
    group

lemma ha_uncutH_iff (n) (k) {z} (hz : z ∈ t.domain) :
    B.bundle.SmoothBundleMapAt C.bundle n (uncutH t B C k) (t z) ↔ SmoothWithin n k t.domain z := by
  rw [← smoothWithinAt_cutH_iff ht hB hC n _ hz]
  exact ⟨fun h => h.congr_of_mem (fun _ hw => (cutH_uncutH t B C k hw).symm) hz,
    fun h => h.congr_of_mem (fun _ hw => cutH_uncutH t B C k hw) hz⟩

lemma smoothOn_cutH {n g} (hg : B.bundle.SmoothBundleMap C.bundle n g) :
    SmoothOn n (cutH t B C g) t.domain :=
  fun _ hz => (smoothWithinAt_cutH_iff ht hB hC n g hz).2 (hg _)

end Yamabe.TorusCap.Boundary.Collar

end

end

end OAI
