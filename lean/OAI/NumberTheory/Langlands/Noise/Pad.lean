module

public import OAI.NumberTheory.Langlands.Noise.Register
import OAI.NumberTheory.Langlands.SplitTest
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Padding and stable sets
-/

public section

namespace OAI.NumberTheory.Langlands.Noise

open EN Lab _root_.Filter Topology

variable {G : Geo finiteKit}
variable {A B C : Lab finiteKit} (x : State G (A.prod B)) (y : State G (A.prod C))

lemma padDist_nonneg : 0 ≤ padDist x y := dist_nonneg

lemma padDist_comm : padDist x y = padDist y x := by
  unfold padDist
  rw [← dist_push (padSwap A B C).symm, push_symm_push, dist_comm]
  rfl

lemma push_padSwap (a : State G A) (b : State G B) (c : State G C) :
    push (padSwap A B C) ((a ⊗ₑ b) ⊗ₑ c) = (a ⊗ₑ c) ⊗ₑ b := by
  rw [padSwap, push_trans, push_trans, push_assoc, push_prod, push_refl, push_swap, push_assoc_symm]

lemma dist_pad_le (a : State G A) :
    dist y (a ⊗ₑ 0) ≤ padDist x y + dist x (a ⊗ₑ 0) := by
  have h := dist_triangle (y ⊗ₑ 0) (push (padSwap A B C) (x ⊗ₑ 0))
    (push (padSwap A B C) ((a ⊗ₑ 0) ⊗ₑ 0))
  rw [dist_push, push_padSwap, dist_tens_tens_right, dist_tens_tens_right,
    dist_comm (y ⊗ₑ _)] at h
  exact h

section

variable [Split G]

lemma dist_split_pad_le :
    dist ((split x).1 ⊗ₑ 0) y ≤ padDist x y := by
  unfold padDist
  rw [show padSwap A B C = Gate.swap23 A B C from rfl]
  refine le_trans ?_ (dist_split_fst_le _ _)
  rw [(splitRetraction_split G).append_fst, split_tens]

lemma dist_split_le_pad :
    dist (split x).1 (split y).1 ≤ padDist x y := by
  simpa using (dist_split_fst_le _ _).trans (dist_split_pad_le x y)

lemma padComplete_of_split : PadComplete G := by
  intro A B x h
  have hc : CauchySeq (fun n => (split (x n)).1) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_split_le_pad _ _) h
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at ha
  have t := (h.comp tendsto_atTop_diagonal).add ha
  rw [add_zero] at t
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) t
  apply (dist_triangle _ ((split (x n)).1 ⊗ₑ 0) _).trans
  rw [dist_tens_tens_right, dist_comm (x n)]
  exact add_le_add (dist_split_pad_le _ _) le_rfl

end

lemma Physical.padComplete (h : Physical G) : PadComplete G :=
  h.descent.elim (fun _ => padComplete_of_split) id

section Stable

variable {Z : ∀ A, Set (State G A)} (hz : Stable Z)

lemma unpad_of_split_mem
    (hc : ∀ A, IsClosed (Z A))
    (hs : ∀ A B, ∀ x ∈ Z (Lab.prod A B), (split x).1 ∈ Z A)
    (B : ℕ → Lab finiteKit) (x : ∀ n, State G (A.prod (B n))) {y : State G A}
    (hx : ∀ n, x n ∈ Z _)
    (h : Tendsto (fun n => dist (x n) (y ⊗ₑ 0)) atTop (𝓝 0)) :
    y ∈ Z A := by
  have hy : Tendsto (fun n => (split (x n)).1) atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h
    simpa using dist_split_fst_le (x n) (y ⊗ₑ 0)
  exact (hc A).mem_of_tendsto hy (Eventually.of_forall fun n => hs _ _ _ (hx n))

include hz

lemma Stable.zero (A) : (0 : State G A) ∈ Z A := by simpa using hz.anchor A 0

lemma Stable.coneAdd {a b : State G A} (ha : a ∈ Z A) (hb : b ∈ Z A) :
    coneAdd a b ∈ Z A :=
  hz.dilate 2 (hz.convex A ha hb (by norm_num) (by norm_num))

lemma Stable.warm [IsCone G] {a : State G A} (ha : a ∈ Z A) (t : ℝ) :
    warm a t ∈ Z A := by
  rw [← coneAdd_anchor]
  exact hz.coneAdd ha (hz.anchor A t)

end Stable

lemma stable_height {V : Type} (W : World finiteKit V) [GoodWorld W] :
    Stable (fun A => {x : State W.gen A | W.height x = 0}) := by
  have hnn (A : Lab finiteKit) (x : State W.gen A) := WorldLaw.height_nonneg (W := W) x
  have hc (A : Lab finiteKit) : IsClosed {x : State W.gen A | W.height x = 0} := by
    convert (WorldLaw.height_lsc (W := W) A).isClosed_preimage 0 using 1
    ext x
    exact ⟨Eq.le, fun h => le_antisymm h (hnn _ _)⟩
  constructor
  · exact hc
  · intro A
    have hc' := WorldLaw.convex (W := W) A ∅ 0
    simp only [EGeoConvex, baseCost, Finset.sum_empty, EReal.coe_zero, sub_zero] at hc'
    intro x hx y hy t ht ht'
    apply le_antisymm _ (hnn _ _)
    have hx' : W.height x ≤ ↑(0:ℝ) := by rw [EReal.coe_zero]; exact le_of_eq hx
    have hy' : W.height y ≤ ↑(0:ℝ) := by rw [EReal.coe_zero]; exact le_of_eq hy
    simpa using hc' hx' hy' ht ht'
  · intro A t
    exact (WorldLaw.height_warm (W := W) 0 t).trans (WorldLaw.height_zero A)
  · intro A B g x hx
    exact (WorldLaw.height_push (W := W) g x).trans hx
  · intro A B x y hx hy
    exact (WorldLaw.height_tens (W := W) x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (zero_add _))
  · intro A x t hx
    change W.height x = 0 at hx
    change W.height (dilate t x) = 0
    rcases le_or_gt t 0 with h|h
    · have : dilate t x = dilate 0 x := by simp [dilate, max_eq_right h]
      rw [this, zero_dilate, WorldLaw.height_zero]
    · rw [WorldLaw.height_hom (W := W) x h, hx, mul_zero]
  · intro A B x y hx h
    refine unpad_of_split_mem hc ?_ B x hx h
    intro A B z hz
    have l := SplitCost.le (W := W) ∅ 0 (fun _ => isSplit_zero ..) z
    simp only [World.localCost, baseCost, Finset.sum_empty, EReal.coe_zero, sub_zero,
      splitProj, WorldLaw.height_tens] at l
    apply le_antisymm _ (hnn _ _)
    exact (le_add_of_nonneg_right (hnn _ _)).trans (l.trans (le_of_eq hz))

end OAI.NumberTheory.Langlands.Noise
