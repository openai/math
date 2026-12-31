module
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.WallCrop

/-! Comparing gross crop powers. -/
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Wall AG Farm

variable {R : Roster} {S : Shape R} {O : Layer S} {Y : Farm O}
  {C : Y.Crop} {u v : EPicR Y.special.gd}

public theorem gross_lower (h : C.Honest)
    (hu : u ∈ Y.special.gd.weak)
    {r : ℝ} (hr : 0 ≤ r)
    (le : v - r • u ∈ Y.special.gd.weak) :
    r^C.dim * C.gross u ≤ C.gross v := by
  have hv : v ∈ Y.special.gd.weak := by
    simpa using add_mem le (PointedCone.smul_mem _ hr hu)
  rw [Crop.gross,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold Crop.load
  suffices ∀ n xs, (∀ x ∈ xs, x ∈ Y.special.gd.weak) →
      r^n * C.mass (List.replicate n u ++ xs) i ≤ C.mass (List.replicate n v ++ xs) i
      from by simpa using this C.dim [] (by simp)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro xs hxs
    rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append]
    have k := ih (u::xs) (by simpa [hu] using hxs)
    rw [h.cup_perm List.perm_middle,h.cup_perm List.perm_middle] at k
    rw [pow_succ',mul_assoc]
    apply (mul_le_mul_of_nonneg_left k hr).trans
    have a : 0 ≤ C.mass ((v-r•u)::(List.replicate n v ++ xs)) i := by
      apply h.positive
      intro x hx
      simp only [List.mem_cons,List.mem_append,List.mem_replicate] at hx
      rcases hx with rfl | ⟨_,rfl⟩ | z
      · exact le
      · exact hv
      · exact hxs _ z
    rwa [sub_eq_add_neg,h.cup_add,h.neg,h.cup_smul,← sub_eq_add_neg,sub_nonneg] at a

end OAI.NumberTheory.Langlands.LatticeModifications.Point
