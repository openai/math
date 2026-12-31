module

public import OAI.NumberTheory.Langlands.LatticeModifications.SimplexDefs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Positivity

/-! Elementary facts about `simplex` and `simplexVol`. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {ι : Type*} [Fintype ι] {v g : ι → ℝ} {a b : ℝ}

theorem measurableSet_simplex (v : ι → ℝ) (b : ℝ) :
    MeasurableSet (simplex v b) := by
  have hc : Continuous (v ⬝ᵥ ·) := by unfold dotProduct; fun_prop
  exact (measurableSet_Ici (a := 0)).inter (measurableSet_lt hc.measurable measurable_const)

theorem simplex_mono (v : ι → ℝ) (h : a ≤ b) : simplex v a ⊆ simplex v b :=
  fun _ hg => ⟨hg.1, hg.2.trans_le h⟩

theorem simplex_of_nonpos (hv : 0 ≤ v) (hb : b ≤ 0) :
    simplex v b = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hg =>
    (dotProduct_nonneg_of_nonneg hv hg.1).not_gt (hg.2.trans_le hb)

theorem coord_lt_of_mem_simplex (hv : ∀ i, 0 < v i) (hg : g ∈ simplex v b)
    (i : ι) : g i < b / v i := by
  rw [lt_div_iff₀ (hv i), mul_comm]
  refine lt_of_le_of_lt ?_ hg.2
  exact Finset.single_le_sum (f := fun j => v j * g j)
    (fun j _ => mul_nonneg (hv j).le (hg.1 j)) (Finset.mem_univ i)

theorem simplexVol_of_nonpos (v : ι → ℝ) (hb : b ≤ 0) : simplexVol v b = 0 :=
  ite_eq_left hb

theorem simplexVol_of_pos (v : ι → ℝ) (hb : 0 < b) :
    simplexVol v b = b ^ Fintype.card ι / (Fintype.card ι).factorial / ∏ i, v i :=
  ite_eq_right hb.not_ge

theorem simplexVol_eq [Nonempty ι] (v : ι → ℝ) (b : ℝ) :
    simplexVol v b = max b 0 ^ Fintype.card ι / (Fintype.card ι).factorial / ∏ i, v i := by
  rcases le_or_gt b 0 with h|h
  · rw [simplexVol_of_nonpos _ h, max_eq_right h, zero_pow Fintype.card_ne_zero, zero_div, zero_div]
  · rw [simplexVol_of_pos _ h, max_eq_left h.le]

theorem simplexVol_pos (hv : ∀ i, 0 < v i) (hb : 0 < b) : 0 < simplexVol v b := by
  rw [simplexVol_of_pos _ hb]
  have := Finset.prod_pos (s := Finset.univ) (fun i _ => hv i)
  have := Nat.factorial_pos (Fintype.card ι)
  positivity

theorem simplexVol_nonneg (hv : ∀ i, 0 < v i) (b : ℝ) : 0 ≤ simplexVol v b := by
  rcases le_or_gt b 0 with h|h
  · exact ge_of_eq (simplexVol_of_nonpos _ h)
  · exact (simplexVol_pos hv h).le

theorem continuous_simplexVol [Nonempty ι] (v : ι → ℝ) :
    Continuous (simplexVol v) := by
  rw [show _ = fun b => _ from funext (simplexVol_eq v)]
  fun_prop

end OAI.NumberTheory.Langlands.LatticeModifications
