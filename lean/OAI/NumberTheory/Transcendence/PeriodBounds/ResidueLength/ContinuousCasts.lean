module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic
public import Mathlib.Order.Filter.Prod
public import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Order.ProjIcc

/-!
# Continuous casts

Preliminaries for *Arithmetic estimates*§H4c realized diagrams:
possibly large spaces, maps into spaces varying with the rehearsal,
and casts (forward maps of realizations) not exact.
To enable uniform assertions we choose *one filter*
of rehearsals and *continuous* casts,
with an eventual continuity modulus at each point.

Here is a general tool. To extend maps chosen arbitrarily on a finite
set, pull toward each sample value by 100% in its nearest-point
region, tapering over a margin. Anywhere, one full-strength pull has
occurred; thus the result belongs to the convex hull of nearby
values. (We test balls.) This is a version of the standard
Dugundji extension idea, not aiming to be optimal.

If the original (discontinuous) maps recover distances in the limit,
this achieves continuity and asymptotic equicontinuity at the cost
of passing to a larger index type (not changing the filter on
original indices). Pointwise the modified maps agree with the original
ones eventually.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Basting

open OAI.NumberTheory.Transcendence.Schanuel.CAT Filter
open scoped Topology unitInterval

section
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [Space Y]

private lemma pull_one (z t : X) : ∃ w : C(X, I),
    (∀ x, dist x z ≤ dist x t → w x = 1) ∧
    (∀ x, w x ≠ 0 → dist z t ≤ 3 * dist x t) := by
  rcases eq_or_ne z t with rfl | h
  · exact ⟨ContinuousMap.const _ 1, fun _ _ => rfl, fun _ _ => by rw [dist_self]; positivity⟩
  have pos := dist_pos.mpr h
  refine ⟨⟨fun x => Set.projIcc 0 1 zero_le_one ((6 * dist x t) / dist z t - 2), by fun_prop⟩,
    fun x hx => ?_, fun x hx => ?_⟩
  · refine Set.projIcc_of_right_le zero_le_one ?_
    rw [le_sub_iff_add_le, le_div_iff₀ pos]
    linarith [dist_triangle z x t, dist_comm x z]
  · by_contra! hd
    refine hx (Set.projIcc_of_le_left zero_le_one ?_)
    rw [sub_nonpos, div_le_iff₀ pos]
    linarith

private lemma pull (s : Finset X) (z : X) : ∃ w : C(X, I),
    (∀ x, (∀ t ∈ s, dist x z ≤ dist x t) → w x = 1) ∧
    (∀ x, w x ≠ 0 → ∀ t ∈ s, dist z t ≤ 3 * dist x t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨ContinuousMap.const _ 1, fun _ _ => rfl, by simp⟩
  | @insert t s _ ih =>
    obtain ⟨u, one, good⟩ := pull_one z t
    obtain ⟨v, ones, goods⟩ := ih
    have hc : Continuous (fun x => u x * v x) :=
      continuous_induced_rng.mpr (u.continuous.subtype_val.mul v.continuous.subtype_val)
    refine ⟨⟨_, hc⟩, ?_, ?_⟩ <;> simp only [Finset.forall_mem_insert, ContinuousMap.coe_mk]
    · rintro x ⟨h, k⟩
      rw [one x h, ones x k, mul_one]
    · exact fun x h => ⟨good x (left_ne_zero_of_mul h), goods x (right_ne_zero_of_mul h)⟩

/-- `f` takes values in every ball containing the nearby sample values
(at radius three times the distance to a sample). -/
def Adapts (s : Finset X) (a : X → Y) (f : C(X, Y)) : Prop :=
  ∀ t ∈ s, ∀ x y r, (∀ z ∈ s, dist z t ≤ 3 * dist x t → dist (a z) y ≤ r) →
    dist (f x) y ≤ r

lemma adapts (s : Finset X) (a : X → Y) : ∃ f, Adapts s a f := by
  classical
  rcases isEmpty_or_nonempty X with h | ⟨⟨x₀⟩⟩
  · exact ⟨⟨a, continuous_of_discreteTopology⟩, fun t => isEmptyElim t⟩
  choose w one good using pull s
  have aux (u : Finset X) (hu : u ⊆ s) : ∃ f : C(X, Y), ∀ x, (∃ z ∈ u, w z x = 1) →
      ∀ t ∈ s, ∀ y r, (∀ z ∈ s, dist z t ≤ 3 * dist x t → dist (a z) y ≤ r) →
        dist (f x) y ≤ r := by
    induction u using Finset.induction_on with
    | empty => exact ⟨ContinuousMap.const _ (a x₀), by simp⟩
    | @insert z u _ ih =>
      obtain ⟨f, hf⟩ := ih ((Finset.subset_insert _ _).trans hu)
      refine ⟨⟨fun x => chord (f x) (a z) (w z x), by fun_prop⟩, ?_⟩
      rintro x ⟨v, hv, hvx⟩ t ht y r h
      dsimp only [ContinuousMap.coe_mk]
      have hz (hx : w z x ≠ 0) := h z (hu (Finset.mem_insert_self ..)) (good z x hx t ht)
      rcases Finset.mem_insert.mp hv with rfl | e
      · rw [hvx]
        simpa using hz (by rw [hvx]; exact one_ne_zero)
      have d := hf x ⟨_, e, hvx⟩ t ht y r h
      rcases eq_or_ne (w z x) 0 with h0 | hn
      · simpa [h0]
      have p := dist_chord_le (f x) (a z) y y (w z x)
      have p' : dist (chord (f x) (a z) (w z x)) (chord y y (w z x)) ≤ r := by
        refine p.trans ?_
        have := (w z x).prop.left
        have := sub_nonneg.mpr (w z x).prop.right
        linear_combination (1 - (w z x : ℝ)) * d + (w z x : ℝ) * hz hn
      simpa using p'
  obtain ⟨f, hf⟩ := aux s (fun _ => id)
  refine ⟨f, fun t ht x => hf x ?_ t ht⟩
  obtain ⟨z, hz, h⟩ := s.exists_min_image (dist x) ⟨t, ht⟩
  exact ⟨z, hz, one z x h⟩

def baste (s : Finset X) (a : X → Y) : C(X, Y) := (adapts s a).choose

lemma baste_eq {s : Finset X} {x : X} (hx : x ∈ s) (a : X → Y) :
    baste s a x = a x := by
  apply dist_le_zero.mp
  refine (adapts s a).choose_spec x hx x _ 0 fun z _ h => ?_
  simp only [dist_self, mul_zero, dist_le_zero] at h
  rw [h, dist_self]

end

variable {D J X : Type*} [MetricSpace X] {Y : J → Type*}
    [∀ j, MetricSpace (Y j)] [∀ j, Space (Y j)]
    {sd : Filter D} {l : Filter J}
    {s : D → Finset X}
    (hs : ∀ x, ∀ᶠ d in sd, x ∈ s d)

include hs

lemma eventually_baste (a : ∀ j, X → Y j) (x : X) :
    ∀ᶠ i in sd.curry l, baste (s i.1) (a i.2) x = a i.2 x := by
  rw [eventually_curry_iff]
  exact (hs x).mono fun _ h => Eventually.of_forall fun _ => baste_eq h _

lemma eventually_baste_dist (a : ∀ j, X → Y j)
    (u : J → ℝ) (hu : ∀ j, 0 < u j)
    (ha : ∀ x y, Tendsto (fun j => dist (a j x) (a j y) / u j) l (𝓝 (dist x y)))
    (x : X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in sd.curry l, ∀ y, dist (baste (s i.1) (a i.2) y) (baste (s i.1) (a i.2) x) / u i.2
      ≤ 3 * dist y x + ε := by
  rw [eventually_curry_iff]
  filter_upwards [hs x] with d hx
  have h : ∀ᶠ j in l, ∀ z ∈ s d, dist (a j z) (a j x) / u j ≤ dist z x + ε :=
    (eventually_all_finset _).mpr fun z _ =>
      (ha z x).eventually (ge_mem_nhds (lt_add_of_pos_right _ he))
  filter_upwards [h] with j hj y
  rw [baste_eq hx, div_le_iff₀ (hu j)]
  refine (adapts (s d) (a j)).choose_spec x hx y _ _ (fun z hz hzy => ?_)
  rw [← div_le_iff₀ (hu j)]
  exact (hj z hz).trans (add_le_add hzy le_rfl)

end OAI.NumberTheory.Transcendence.PeriodBounds.Basting
