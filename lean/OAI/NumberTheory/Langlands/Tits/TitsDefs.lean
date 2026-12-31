module

public import OAI.NumberTheory.Langlands.CAT0Defs
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Directions at infinity: definitions

We take a direction (with speed) to be a compatible family of rays, one from each
base point. This avoids carrying a chosen base point or changing representatives.
Speed is `dist ξ 0` by construction of the Tits metric.

For a complete CAT(0) space one such ray determines a direction uniquely.
The Busemann sign and normalization here follow Paper 7 Nonpositive curvature: the convex sign and with a factor of speed.
-/

@[expose] public section

noncomputable section

open Set Filter

namespace OAI.NumberTheory.Langlands

/-- Metric direction with speed: a compatible family of rays, one for each origin.
Negative time on a ray returns the origin. -/
@[ext]
structure Tits (X : Type*) [MetricSpace X] where
  ray : X → ℝ → X
  ray_nonpos (o : X) {t : ℝ} (ht : t ≤ 0) : ray o t = o
  ray_dist_le (o p : X) (t : ℝ) : dist (ray o t) (ray p t) ≤ dist o p
  exists_speed : ∃ a : ℝ, 0 ≤ a ∧ ∀ (o : X) (s t : ℝ), 0 ≤ s → 0 ≤ t →
    dist (ray o s) (ray o t) = |s - t| * a

namespace Tits

variable {X : Type*} [MetricSpace X]

instance : Zero (Tits X) where
  zero := {
    ray := fun o _ => o
    ray_nonpos := fun _ {_} _ => rfl
    ray_dist_le := fun _ _ _ => le_rfl
    exists_speed := ⟨0, le_rfl, by simp⟩
  }

instance : Inhabited (Tits X) := ⟨0⟩

@[simp] lemma zero_ray (o : X) (t : ℝ) : (0 : Tits X).ray o t = o := rfl
@[simp] lemma ray_zero (ξ : Tits X) (o : X) : ξ.ray o 0 = o := ξ.ray_nonpos o le_rfl

/-- Set of distance-to-time ratios, including zero. -/
def ratios (ξ η : Tits X) : Set ℝ :=
  insert 0 {a | ∃ (o : X) (t : ℝ), 0 < t ∧ dist (ξ.ray o t) (η.ray o t) / t = a}

instance : Dist (Tits X) :=
  ⟨fun ξ η => sSup (ratios ξ η)⟩

variable {ξ η : Tits X}

lemma dist_le (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ (o : X) (t : ℝ), 0 < t → dist (ξ.ray o t) (η.ray o t) ≤ t * a) :
    dist ξ η ≤ a := by
  apply csSup_le (s := ratios ξ η) ⟨0, mem_insert _ _⟩
  rintro _ (rfl | ⟨o, t, ht, rfl⟩)
  · exact ha
  · exact (div_le_iff₀' ht).mpr (h o t ht)

lemma bddAbove_ratios (ξ η : Tits X) : BddAbove (ratios ξ η) := by
  obtain ⟨a, ha, ha'⟩ := ξ.exists_speed
  obtain ⟨b, hb, hb'⟩ := η.exists_speed
  use a + b
  rintro _ (rfl | ⟨o, t, ht, rfl⟩)
  · exact add_nonneg ha hb
  · apply (div_le_iff₀' ht).mpr
    rw [mul_add]
    have h := add_le_add (ha' o t 0 ht.le le_rfl).le (hb' o t 0 ht.le le_rfl).le
    simp only [ray_zero, sub_zero, abs_of_pos ht] at h
    rw [dist_comm (η.ray o t)] at h
    exact (dist_triangle _ o _).trans h

lemma le_dist (ξ η : Tits X) : 0 ≤ dist ξ η :=
  le_csSup (bddAbove_ratios ..) (mem_insert _ _)

lemma dist_ray_le (ξ η : Tits X) (o : X) {t : ℝ} (ht : 0 ≤ t) :
    dist (ξ.ray o t) (η.ray o t) ≤ t * dist ξ η := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  exact (div_le_iff₀' ht).mp (le_csSup (bddAbove_ratios ..) (Or.inr ⟨o, t, ht, rfl⟩))

lemma dist_le_comm (ξ η : Tits X) : dist ξ η ≤ dist η ξ :=
  dist_le _ (le_dist ..) fun o t ht => by
    rw [dist_comm]
    exact dist_ray_le η ξ o ht.le

instance : MetricSpace (Tits X) where
  dist_self ξ := le_antisymm (dist_le _ le_rfl fun _ _ _ => by simp) (le_dist ..)
  dist_comm ξ η := le_antisymm (dist_le_comm ..) (dist_le_comm ..)
  dist_triangle ξ η ζ := by
    apply dist_le _ (add_nonneg (le_dist ..) (le_dist ..))
    intro o t ht
    rw [mul_add]
    exact (dist_triangle ..).trans
      (add_le_add (dist_ray_le ξ η o ht.le) (dist_ray_le η ζ o ht.le))
  eq_of_dist_eq_zero {ξ η} h := by
    ext o t
    rcases le_total t 0 with ht | ht
    · rw [ray_nonpos _ _ ht, ray_nonpos _ _ ht]
    have h' := dist_ray_le ξ η o ht
    rwa [h, mul_zero, dist_le_zero] at h'

lemma dist_ray (ξ : Tits X) (o : X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (ξ.ray o s) (ξ.ray o t) = |s - t| * dist ξ 0 := by
  obtain ⟨a, ha, ha'⟩ := ξ.exists_speed
  suffices h : dist ξ 0 = a by rw [h]; exact ha' o _ _ hs ht
  apply le_antisymm
  · apply dist_le a ha
    intro p u hu
    simpa only [zero_ray, ray_zero, sub_zero, abs_of_pos hu] using (ha' p u 0 hu.le le_rfl).le
  · have h := ha' o 1 0 zero_le_one le_rfl
    have h' := dist_ray_le ξ 0 o (t := 1) zero_le_one
    simp only [ray_zero, zero_ray, sub_zero, abs_one, one_mul] at h h'
    rwa [h] at h'

/-- Busemann value with respect to base point `o`, scaled by speed. -/
def busemann (ξ : Tits X) (o x : X) : ℝ :=
  limUnder atTop fun t : ℝ =>
    (dist x (ξ.ray o t) ^ 2 - t ^ 2 * dist ξ 0 ^ 2) / (2 * t)

end Tits
end OAI.NumberTheory.Langlands
