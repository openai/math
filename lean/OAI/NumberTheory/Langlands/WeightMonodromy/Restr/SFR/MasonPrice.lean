module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Mason
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Price
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.ChipRules

/-!
Bound after pasting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {C : Ac} [Abel C] [Measured C] {V A : Type} [Fintype V] [Fintype A] {K : GField}
  {D : Diagram C V (Option A) K.G} {W : World V (Option A) K.G} {c L c' : ℝ}

open Chips

theorem mason.bound (price : Price c L c') (span : W.span = 1/10) (hn : 0 ≤ W.n)
    (bd : D.Bounded W (Budget.arith K c L))
    {x} (hx : 0 ≤ width x) {a} (hd : 0 ≤ W.degree a)
    {t} (ht : 0 ≤ t) {w} (hw : 0 < w)
    {J : Band K.G} {S M} (hJ : Narrow J S M) :
    (mason D W).rank x a id (fun _ => w) (fun _ => J) t ≤
      width x * cost w J + W.degree a * mass w J +
        error c' (width x) (W.degree a) (W.dot t) w S (NumberField.rootDiscr K) M := by
  let e := error c' (width x) (W.degree a) (W.dot t) w S (NumberField.rootDiscr K) M
  have hT : 0 ≤ W.dot t := Finset.sum_nonneg fun v _ => mul_nonneg (hn v) (ht v)
  have he : 0 ≤ e :=
    error_nonneg ((by norm_num : (0:ℝ)≤8).trans price.large) hJ.radius.le _ _ _ _ _ _
  apply (mason.sum_bound ..).trans
  calc
    _ ≤ ∑ i, (width x * cost w (part J i) + W.degree a * mass w (part J i) + e/3) := by
      refine Finset.sum_le_sum fun i _ => ?_
      obtain ⟨e', budget, le⟩ := price.apply hx hd hT hw (narrow hJ i) (ne _ _)
      exact (bd hx hd ht hw (by rw [World.Short, span]; exact thin ..) budget).trans
        (add_le_add le_rfl le)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_mass, sum_cost, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hf : (Fintype.card (Index J) : ℝ) ≤ 3 := by exact_mod_cast few hJ
      exact add_le_add le_rfl
        ((mul_le_mul_of_nonneg_right hf (div_nonneg he (by norm_num))).trans
          (by change 3 * (e/3) ≤ e; linarith))

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
