module

import OAI.Combinatorics.Langlands.GapSup
public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial.Refrain

/-!
# Arrays paid by sticker weight
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Aerial


open Filter
open scoped Ac Topology

set_option autoImplicit false

universe u

variable {I : Type u} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  {L : I → Type*} [∀ i, Fintype (L i)]

structure Sample (U : UFrame I) (L : I → Type*) [∀ i, Fintype (L i)]
    (w u : I → ℝ) (dust : ∀ i, Finset (L i)) (r : ℝ) : Prop where
  nonneg (i) : 0 ≤ w i
  cost : Tendsto (fun i => Fintype.card (L i) * w i / u i) U.f (𝓝 r)
  vanishes : Tendsto (fun i => (dust i).card * w i / u i) U.f (𝓝 0)

abbrev Strips (X : Aerial C) (v : Viewport U) (L : I → Type*) :=
  ∀ i, L i → Sb (X.bus v i)

variable {X : Aerial C} {v : Viewport U}

def roll (t : X.Strips v L) : X.Frames v :=
  fun i => Finset.univ.sup (t i)

variable [∀ i, Measured (C i)]

structure Stickers (w : I → ℝ) (dust : ∀ i, Finset (L i)) (h r c : ℝ)
    (t : X.Strips v L) : Prop extends Sample U L w X.unit dust r where
  crowns : ∀ b : ℝ, c < b → ∀ᶠ i in U.f, ∀ j, AtRate (v.width i * h) (b*w i) (t i j)

namespace Stickers

open Combinatorics.Langlands

variable [∀ i, LocalCore (C i)]
  {w : I → ℝ} {dust : ∀ i, Finset (L i)}
  {h r c : ℝ} {t : X.Strips v L}

lemma charged (a : Stickers w dust h r c t) :
    Charged v h (c*r) (roll t) where
  bound B hB := by
    obtain ⟨b, bc, bp⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin (a := c) (s := Set.Ioi c))).and
      (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const r).eventually
        (gt_mem_nhds hB))).exists
    filter_upwards [a.crowns b bc,
      (a.cost.const_mul b).eventually (ge_mem_nhds bp)] with i hi le
    refine (AtRate.sum _ _ (fun _ => b * w i) (fun j _ => hi j)).mono le_rfl ?_
    rw [← mul_div_assoc, div_le_iff₀ (X.unit_pos i)] at le
    simpa [mul_left_comm, mul_comm, mul_assoc] using le

variable [Serre.Available.{u}]

lemma misses (a : Stickers w dust h r c t)
    {y : X.Frames v} {p} (e : (X.sound v).Shows y p)
    {b : ℝ} (bp : 0 ≤ b)
    (hit : ∀ᶠ i in U.f, ∀ j ∉ dust i, gap (t i j) (y i) ≤ v.width i * (b*w i)) :
    gap ((X.sound v).capture (roll t)) p ≤ b*r := by
  classical
  let B := max h 0 * (c+1)
  rw [← show b*r + B * 0 = b*r by ring]
  refine le_of_tendsto_of_tendsto (a.charged.shows.gap e)
    ((a.cost.const_mul b).add (a.vanishes.const_mul B)) ?_
  filter_upwards [a.crowns _ (lt_add_one _), hit] with i hi g
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  change _ / (v.width i * X.unit i) ≤ _
  rw [div_mul_eq_div_div, div_le_div_iff_of_pos_right (X.unit_pos i), div_le_iff₀ (v.width_pos i)]
  refine (gap_sup_left ..).trans ?_
  calc
    _ ≤ ∑ j : L i, (v.width i * (b*w i) +
        if j ∈ dust i then v.width i * (B*w i) else 0) := by
      apply Finset.sum_le_sum
      intro j _
      split
      · refine le_add_of_nonneg_of_le
          (mul_nonneg (v.width_pos i).le (mul_nonneg bp (a.nonneg i))) ?_
        simp only [gap]
        refine (sub_le_self _ ((len _).sb_nonneg _)).trans ((hi j).bound.trans_eq ?_)
        rw [show max (v.width i * h) 0 = v.width i * max h 0 by
          rw [mul_max_of_nonneg _ _ (v.width_pos i).le, mul_zero]]
        unfold B; ring
      · rw [add_zero]
        exact g j ‹_›
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp; ring

end Stickers

end OAI.NumberTheory.Langlands.LatticeModifications.Aerial
