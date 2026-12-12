module

public import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.HyperplaneJacobian
public import OAI.NumberTheory.Vojta.Unbounded.ProjectiveRadical
import OAI.NumberTheory.Vojta.Unbounded.RadicalExtension
import OAI.NumberTheory.ABC.HeightBounds
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification

/-!
Omit the largest tail coordinate at each place; the resulting
Jacobian terms sum to the height, up to a bounded error at infinity.
And the radical covers all the local penalties.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.HigherAbc
open OAI.NumberTheory.Transcendence.Arith Gauge Real OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

variable {m : ℕ} {E : Type} [Field E] [NumberField E]
  {a : Fin (m + 2) → E} (v : Place E)

private lemma max_tail (hsum : ∑ j, a j = 0) (hne : ∀ j, a j ≠ 0)
    (k : Fin (m + 1)) (hk : ∀ j : Fin (m + 1), v.abv (a j.succ) ≤ v.abv (a k.succ)) :
    log (v.abvMax a) - arch v (log (m + 1)) ≤ log (v.abv (a k.succ)) := by
  have ha : 0 < v.abvMax a := v.abvMax_pos (Set.finite_range _) (by
    intro h
    exact hne 0 (congrFun h 0))
  have h := v.abv.pos (hne k.succ)
  rw [sub_le_iff_le_add', log_le_iff_le_exp ha, exp_add, exp_log h]
  apply v.abvMax_le (mul_nonneg (exp_pos _).le h.le)
  intro j
  induction j using Fin.cases with
  | zero =>
    rw [Fin.sum_univ_succ] at hsum
    rw [eq_neg_of_add_eq_zero_left hsum, AbsoluteValue.map_neg]
    have hs := (isSeminorm_abv v).sum_bound' (f := fun j : Fin (m + 1) => a j.succ) h.le hk
    rw [Fintype.card_fin, Nat.cast_add_one] at hs
    exact hs
  | succ j =>
    refine (hk j).trans (le_mul_of_one_le_left h.le (one_le_exp (arch_nonneg v (log_nonneg ?_))))
    exact le_add_of_nonneg_left (Nat.cast_nonneg m)

private lemma log_tailJac {x : Fin (m + 1) → E} (hne : ∀ j, x j ≠ 0)
    (k : Fin (m + 1)) :
    log (v.abv (tailJac x k)) = log (v.abv (x k)) - log (v.abv (∏ j, x j)) := by
  have hs : v.abv (if k = Fin.last m then 1 else -1) = 1 := by split <;> simp
  have hp : ∏ j, x j ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hne j)
  rw [tailJac, map_mul, hs, mul_one, map_div₀, log_div
    (v.abv.pos (hne k)).ne' (v.abv.pos hp).ne']

private lemma penalty_tail (h1 : a 0 = 1) (k : Fin (m + 1)) :
    penalty v ((a ∘ Fin.succ) ∘ skip k) ≤ localRad a v := by
  rw [localRad]
  split
  · rename_i h
    rw [penalty_of_unit]
    intro j
    simp only [Function.comp_apply]
    rw [h _ 0, h1, map_one]
  · exact penalty_le ..

private lemma hasMean_score {x : Fin (m + 1) → E} (hne : ∀ j, x j ≠ 0) (sel) :
    HasMean (fun v => log (v.abv (tailJac x (sel v))) - penalty v (x ∘ skip (sel v)))
      (score x sel) :=
  ⟨(finiteSupport_log _ _).sub (finiteSupport_penalty
      (f := fun k => x ∘ skip k) (fun _ _ => hne _) _), rfl⟩

public lemma height_score (hsum : ∑ j, a j = 0) (hne : ∀ j, a j ≠ 0) (h1 : a 0 = 1) :
    ∃ sel, tupleHeight a - log (m + 1) - radical a ≤ score (a ∘ Fin.succ) sel := by
  let x := a ∘ Fin.succ
  have hx j : x j ≠ 0 := hne _
  choose sel hsel using fun (v : Place E) => v.exists_eq_abvMax (Set.finite_range x)
  refine ⟨sel, ?_⟩
  rw [tupleHeight_eq, ← sub_zero (projectiveHeight a - _)]
  refine ((((OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range _)).sub (hasMean_arch _)).sub
      (hasMean_log (∏ j, x j))).sub (hasMean_localRad hne)).le (hasMean_score hx sel) ?_
  intro v
  rw [log_tailJac v hx]
  exact sub_le_sub
    (sub_le_sub (max_tail v hsum hne _ (fun j =>
      (v.le_abvMax (Set.finite_range x) j).trans_eq (hsel v).symm)) le_rfl)
    (penalty_tail v h1 _)

end OAI.NumberTheory.Vojta.Unbounded.HigherAbc
