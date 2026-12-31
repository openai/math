module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Fabric
public import OAI.NumberTheory.Langlands.LatticeModifications.Fray

/-! # The ceiling, determined by a tariff, profiles and palette lift bound -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

variable {n : ℕ} {E I : Type} [Fintype I] [Finite E]
    (P : I → Profile n E) (T : Tariff) (M : ℝ)

def ceiling :=
  1 + ∑ t ∈ (finite_tags P).toFinset, 4 * T.bill t (radius P M)

lemma ceiling_pos : 0 < ceiling P T M :=
  add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by norm_num) (T.bill_nonneg _ (radius_pos _ M).le))

lemma le_ceiling {t} (h : t ∈ tags P) :
    4 * T.bill t (radius P M) ≤ ceiling P T M := by
  unfold ceiling
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  exact Finset.single_le_sum (f := fun s => 4 * T.bill s (radius P M))
    (fun _ _ => mul_nonneg (by norm_num) (T.bill_nonneg _ (radius_pos _ M).le))
    ((finite_tags P).mem_toFinset.mpr h)

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
