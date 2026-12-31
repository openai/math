module

public import OAI.NumberTheory.Langlands.LatticeModifications.Convex
public import OAI.NumberTheory.Langlands.LatticeModifications.Surface
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Extrapolating lower bounds from insertion gains

Positive displacement rank bounded below at every low height gives a
linear lower bound at every height.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Set Topology

variable {A : Type*} [Lattice A] [Ranked A] [Lowers A]

lemma IsOfferPath.extrapolate {p : ℝ → A} (e : IsOfferPath p)
    {g : A} {L : ℝ}
    (h : ∀ t : ℝ, 0 < t → ∀ r < L, ∃ d > 0, d * r ≤ clip (p t) g d)
    (c) (hc : 0 ≤ c) : c * L ≤ gap (p c) g := by
  rcases hc.eq_or_lt with rfl|hc
  · simpa using gap_nonneg _ _
  let f t := (c - t) * (L - t)
  have tf : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    ((continuous_const.sub continuous_id).mul (continuous_const.sub continuous_id)).continuousWithinAt
  suffices f 0 ≤ gap (p c) g by simpa [f]
  apply le_of_tendsto tf
  filter_upwards [Ioo_mem_nhdsGT hc] with t ht
  obtain ⟨d, hd, hlow⟩ := h t ht.1 (L - t) (sub_lt_self L ht.1)
  have hs := (convexOn_iff_slope_mono_adjacent.mp (e.convexOn_gap g)).2
    (mem_univ _) (mem_univ _) (sub_lt_self t hd) ht.2
  rw [sub_sub_cancel, e.gap_sub _ (mem_univ _) (sub_le_self _ hd.le),
    sub_sub_cancel] at hs
  exact ((le_div_iff₀' (sub_pos.mpr ht.2)).mp
    (((le_div_iff₀' hd).mpr hlow).trans hs)).trans (sub_le_self _ (gap_nonneg ..))

variable [OrderBot A] {X : Type*} [TopologicalSpace X] {P : Surface X A}
    {D : Set X}

lemma Surface.Rich.shelf (r : P.Rich D) (o : IsOpen D) :
    IsOfferPath (fun t => P.env D (fun _ => t)) where
  isLower := isLowerSet_univ
  lower_eq t _ _ ha :=
    (Forms.env ((r.forms (.const o t)).lower ha)).symm

end OAI.NumberTheory.Langlands.LatticeModifications
