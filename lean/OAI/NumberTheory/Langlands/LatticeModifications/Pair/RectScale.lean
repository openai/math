module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RectSwap
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Scaling rectangular error

If all lengths available, padding by a spectator scales
the optimal error exactly by its length.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {S : Ac} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
  {A B D X Y : S} {U : Sb (X ⊗ₒ Y)} {d : ℝ}

lemma RectNear.left_mul (h : RectNear U d) (D : S) :
    RectNear (padL D U) (len S D * d) := by
  obtain ⟨_, v, e⟩ := h
  refine ⟨_, v.padL D, ?_⟩
  rw [padL_dist]
  exact mul_le_mul_of_nonneg_left e ((len S).nonneg _)

/-- Combine two left pads. -/
lemma RectPair.combine :
    RectPair (A ⊗ₒ D) B U d ↔ RectPair A B (padL D U) d := by
  unfold RectPair
  rw [padL_assoc, padR_pull, tMap_aid]
  have epi : ((tAssoc A D X).hom ▷ₐ (Y ⊗ₒ B)).Epic :=
    ((tRight (Y ⊗ₒ B)).iso _).hom_epic
  constructor
  · intro h
    rw [← epi.push_pull (padR ..)]
    exact h.push _ _
  · intro h
    exact h.pull _ _

lemma RectPair.left_mul (h : RectPair A B U d) (D : S) :
    RectPair A B (padL D U) (len S D * d) := by
  rw [← combine]
  refine RectPair.iso ?_ (tBraid A D) (IsoA.refl B)
  rw [combine, RectPair, pad_comm D]
  exact RectNear.left_mul h _

lemma RectApprox.left (h : RectApprox U d) (D : S) :
    RectApprox (padL D U) (len S D * d) := by
  intro e lt
  obtain ⟨p, p₀, p₁⟩ : ∃ p > d, len S D * p ≤ e := by
    rcases ((len S).nonneg D).eq_or_lt with k|k
    · exact ⟨_, lt_add_one _, by simpa [← k] using lt.le⟩
    · exact ⟨_, (lt_div_iff₀' k).mpr lt, (mul_div_cancel₀ _ k.ne').le⟩
  obtain ⟨A, B, a, b, w⟩ := h.atPair p p₀
  exact ⟨A, B, a, b, RectNear.mono (w.left_mul D) p₁⟩

lemma RectApprox.right (h : RectApprox U d) (D : S) :
    RectApprox (padR D U) (len S D * d) := by
  have eq := right_swap D ((tBraid X Y).hom.push U)
  rw [← Mor.seq_push, tSymmetry, Mor.aid_push] at eq
  rw [eq]
  exact (h.swap.left D).swap.push _ _

lemma RectApprox.drop_battery (h : RectApprox (padL D U) d) (b : len S D = 1) :
    RectApprox U d := by
  intro e lt
  obtain ⟨A, B, a, b', w⟩ := h.atPair e lt
  exact ⟨A ⊗ₒ D, B, by simp [a,b], b', RectPair.combine.mpr w⟩

variable [AllLengths S]

lemma RectApprox.left_iff (pos : 0 < len S D) :
    RectApprox (padL D U) (len S D * d) ↔ RectApprox U d := by
  refine ⟨fun h => ?_, fun h => h.left _⟩
  obtain ⟨A, hA⟩ := AllLengths.exists_len (C := S) _ (inv_nonneg.mpr pos.le)
  have a : len S A = _ := hA
  have g := h.left A
  rw [a, inv_mul_cancel_left₀ pos.ne'] at g
  apply drop_battery (D := A ⊗ₒ D) _ (by simp [a, pos.ne'])
  rw [padL_assoc]
  exact g.pull _ _

lemma RectApprox.right_iff (pos : 0 < len S D) :
    RectApprox (padR D U) (len S D * d) ↔ RectApprox U d := by
  refine ⟨fun h => ?_, fun h => h.right _⟩
  have v : RectApprox ((tBraid X Y).hom.push U) d := by
    rw [← left_iff pos, left_swap]
    exact h.swap.pull _ _
  have k := v.swap
  rwa [← Mor.seq_push, tSymmetry, Mor.aid_push] at k

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
