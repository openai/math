module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Wheel
public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Jensen

/-! Smoothing: local estimate, comparing two discrete barycenters
via wheel discrepancy. Compare a microscopic placement with a rare
macroscopic placement; convexity recovers macroscopic prices with small loss. -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open Finset
open scoped Classical BigOperators


variable {X Y K : Type} [Field K]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MetricSpace Y] [CAT0 Y] [Nonempty Y] [CompleteSpace Y]
  {D : Finset X} {k L J : ℕ} [NeZero J] [NeZero k] [NeZero L]

private theorem compare (W : Wheel D L J) (f : X → Y) (x : X)
    {w} (hw : w ∈ D) {B : ℝ}
    (bound : ∀ z, ‖z‖ ≤ radius D L → ∀ y : X, ‖y‖ ≤ k*‖w‖ →
      dist (f (x + z + y)) (f (x + z)) ≤ B) :
    dist (bary (fun i => f (x + micro J w + W.z i)))
      (bary (fun i : W.Ω × Fin (k*J) => f (x + W.z i.1 + rare k w i.2))) ≤
        2*B/(L*J) := by
  apply bary_stable
  intro F hf
  have hj := NeZero.pos J
  have hl := NeZero.pos L
  apply (le_div_iff₀' (by positivity)).mpr
  simp_rw [show ∀ i, x + micro J w + W.z i = x + W.z i + micro J w from
    fun i => add_right_comm .., add_assoc]
  refine W.discrepancy hw k (fun z => F (f (x+z))) ?_
  intro z hz y hy
  rw [← add_assoc]
  exact (hf _ _).trans (bound z hz y hy)

variable {p : Price Y K} [PlacementAPI]

theorem smooth_local (law : p.MetricLaw .trivial)
    (W : Wheel D L J) (f : X → Y) (x : X)
    {T : Test X K} {C} (foot : Foot T D C)
    {B H E : ℝ} (hb : 0 ≤ B)
    (bound : ∀ w ∈ D, ∀ z, ‖z‖ ≤ radius D L → ∀ y : X, ‖y‖ ≤ k*‖w‖ →
      dist (f (x + z + y)) (f (x + z)) ≤ B)
    (large : ∀ z, ‖z‖ ≤ radius D L →
      value (p.along (fun w => f (x + z + (k:ℝ) • w))) T ≤ k*H + E) :
    J * value (p.along (fun w => bary (fun i => f (x + micro J w + W.z i)))) T ≤
      H + E/k + 2*C*B/L := by
  have hj := NeZero.pos J
  have hl := NeZero.pos L
  have hk := NeZero.pos k
  let F (i : W.Ω × Fin (k*J)) (w) := f (x + W.z i.1 + rare k w i.2)
  apply le_trans (mul_le_mul_of_nonneg_left (foot law.toLaw
    (fun w => bary (fun i => F i w)) _ (d := 2*B/(L*J)) (by positivity)
    (fun w hw => by rw [law.gap_eq, dist_comm]; exact compare W f x hw (bound w hw)))
    (by positivity))
  suffices value (p.along (fun w => bary (fun i => F i w))) T ≤ (k*H+E)/(k*J) by
    apply (mul_le_mul_of_nonneg_left (add_le_add this le_rfl) (by positivity)).trans
    apply le_of_eq; field_simp
  apply (jensen law F T).trans
  rw [avg_prod]
  apply avg_le
  intro i
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · simpa [F,rare] using large _ (W.norm i)
  · intro j _ hj
    simpa [F,rare,hj] using value_const law.toLaw (f (x + W.z i)) T

end OAI.NumberTheory.Langlands.Tensor.HeightProof
