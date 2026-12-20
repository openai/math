module
public import OAI.NumberTheory.RankCircuits.SQ.Units

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open Square Module Real NumberField Classical

set_option synthInstance.maxSize 4096


namespace Lump
variable {K S : Type} [Field K] [NumberField K] [Fintype S]

theorem row_low (N : ℕ) (n : 0 < N) (B : Matrix S S K) :
    rowHt B ≤ max 0 (rowHt ((N : K) • B) - log N) := by
  refine rowHt_le.mpr ⟨le_max_left ..,fun σ i => le_trans ?_ (exp_le_exp.mpr (le_max_right ..))⟩
  rw [exp_sub,exp_log (by positivity),le_div_iff₀' (by positivity)]
  simpa [norm_mul, ← Finset.mul_sum] using le_rowHt ((N : K) • B) σ i

variable [Nonempty S]

theorem lump (k : Kit K) (N : ℕ) (n : 0 < N)
    (P : Matrix S S K) (p : Integral P) :
    ∃ A B : Matrix S S K, P = A + (N : K) • B ∧ Integral A ∧ Integral B ∧
      rowHt A ≤ log (Nat.card S) + (log (finrank ℚ K) + k.cost + log N) ∧
      rowHt B ≤ max 0 (max (rowHt P) (rowHt A) + 1 - log N) := by
  let x (i j : S) : 𝓞 K := ⟨_,p i j⟩
  choose a e h using fun i j => SQ.trunc_lift K k n (SQ.trunc K N (x i j))
  choose b ok f using fun i j => SQ.agrees_quo K (e i j).symm
  let A := Matrix.of fun i j => (a i j : K)
  let B := Matrix.of b
  have v : P - A = (N : K) • B := by ext i j; exact f i j
  refine ⟨A,B,sub_eq_iff_eq_add'.mp v,fun i j => (a i j).2,ok,?_,?_⟩
  · have s : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos
    rw [Nat.card_eq_fintype_card]
    refine rowHt_le.mpr ⟨add_nonneg (log_nonneg s) (house_le.mp
      (h (Classical.ofNonempty) (Classical.ofNonempty))).1,fun σ i => ?_⟩
    rw [exp_add,exp_log (by positivity)]
    apply le_trans (Finset.sum_le_sum (fun j _ => (house_le.mp (h i j)).2 σ))
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  · apply le_trans (row_low N n B)
    rw [← v, sub_eq_add_neg P]
    refine max_le_max le_rfl (sub_le_sub_right ?_ _)
    exact (rowHt_add ..).trans_eq (by rw [rowHt_neg])

end Lump

end OAI.NumberTheory.RankCircuits.VF.Forge
