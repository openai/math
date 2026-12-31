module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Debit
public import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
import OAI.NumberTheory.Langlands.BiproDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Matrix defect inequality -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Debit

open Finset
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k} [W.Laws]
variable {δ : {X : W.C} → A.Pt → Mor X X → ℝ}
variable {ι : Type*} {X Y : W.C}

private theorem sum_rat (S : Finset ι) {f : ι → Mor X Y}
    (h : ∀ i, W.score.rat (f i)) : W.score.rat (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact W.score.clear_zero.rat
  | insert _ _ hi ih => rw [sum_insert hi]; exact W.score.rat_add (h _) ih

private theorem sum_strict (S : Finset ι) {f : ι → Mor X Y} {p}
    (h : ∀ i, W.score.StrictAt p (f i)) : W.score.StrictAt p (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact W.score.strictAt_zero _
  | insert _ _ hi ih => rw [sum_insert hi]; exact (h _).add ih

private theorem sum_rank (S : Finset ι) (f : ι → Mor X Y)
    {r : ℝ} (h : ∀ i, W.score.rank (f i) ≤ r) :
    W.score.rank (∑ i ∈ S, f i) ≤ #S * r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm _ r]
    exact (W.score.rank_add ..).trans (add_le_add (h _) ih)

private theorem diagonal (d : W.Debit δ) (p : A.Pt)
    (x : ι → Mor X X) (hx : ∀ i, W.score.rat (x i)) (S : Finset ι) :
    ∃ (Y : W.C) (u : ι → Mor Y X) (v : ι → Mor X Y),
      (∀ i, W.score.Clear (u i)) ∧ (∀ i, W.score.Clear (v i)) ∧
      δ p (∑ i ∈ S, u i ≫ₐ x i ≫ₐ v i) = ∑ i ∈ S, δ p (x i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨X, fun _ => 0, fun _ => 0, fun _ => W.score.clear_zero, fun _ => W.score.clear_zero, ?_⟩
    rw [sum_empty, sum_empty]
    exact (d.strict W.score.clear_zero.rat).mp (W.score.strictAt_zero _)
  | @insert i S hi ih =>
    obtain ⟨Y,u,v,hu,hv,h⟩ := ih
    refine ⟨Langlands.bip X Y, fun j => if j = i then bip.fst else bip.snd ≫ₐ u j,
      fun j => if j = i then bip.inl else v j ≫ₐ bip.inr, ?_, ?_, ?_⟩ <;> dsimp only
    · intro j; split
      · exact W.clear_fst ..
      · exact W.seq.clear (W.clear_snd ..) (hu _)
    · intro j; split
      · exact W.clear_inl ..
      · exact W.seq.clear (hv _) (W.clear_inr ..)
    · rw [sum_insert hi, sum_insert hi, ← h, ite_eq_left rfl, ite_eq_left rfl,
        ← d.bip p (hx i) (sum_rat _ fun j =>
          W.seq.rat (hu j).rat (W.seq.rat (hx j) (hv j).rat))]
      congr 1
      have splitBip (f : Mor X X) (g : Mor Y Y) :
          bip.map f g =
          (bip.fst ≫ₐ f ≫ₐ bip.inl) + (bip.snd ≫ₐ g ≫ₐ bip.inr) := by
        apply bip.ext_out <;> simp [Mor.seq_add]
      rw [splitBip, Mor.sum_seq, Mor.seq_sum]
      refine congrArg (_ + ·) (sum_congr rfl (fun j hj => ?_))
      have ne : j ≠ i := fun e => hi (e ▸ hj)
      simp only [ite_eq_right ne, Mor.seq_assoc]

theorem bound (d : W.Debit δ) [Fintype ι] [DecidableEq ι] {m : ℕ}
    (p) (x : ι → Mor X X) (a : ι → Fin m → Mor X X) (b : Fin m → ι → Mor X X)
    (rat : ∀ i, W.score.rat (x i))
    (h : ∀ i j, W.score.StrictAt p ((if i = j then x i else 0) - ∑ k, b k j ≫ₐ a i k)) :
    ∑ i, δ p (x i) ≤ m * W.size X := by
  obtain ⟨Y,u,v,hu,hv,e⟩ := d.diagonal p x rat univ
  let z (i j : ι) := (if i = j then x i else 0)
  have hs : W.score.StrictAt p (∑ j, ∑ i, u j ≫ₐ (z i j - ∑ k, b k j ≫ₐ a i k) ≫ₐ v i) :=
    sum_strict _ (fun j => sum_strict _ fun i =>
      W.seq.strictAt ((hu j).strictAt p) (W.seq.strictAt (h i j) ((hv i).strictAt p)))
  have diag j : (∑ i, u j ≫ₐ z i j ≫ₐ v i) = u j ≫ₐ x j ≫ₐ v j := by
    rw [sum_eq_single j] <;> simp +contextual [z]
  simp_rw [Mor.sub_seq, Mor.seq_sub, sum_sub_distrib, diag] at hs
  rw [← e]
  refine (d.close hs
    (sum_rat _ fun i => W.seq.rat (hu i).rat (W.seq.rat (rat i) (hv i).rat))).trans ?_
  rw [sub_sub_cancel]
  have factor :
      (∑ j, ∑ i, u j ≫ₐ (∑ k, b k j ≫ₐ a i k) ≫ₐ v i)
        = ∑ k, (∑ j, u j ≫ₐ b k j) ≫ₐ (∑ i, a i k ≫ₐ v i) := by
    -- j,i,k versus k,j,i
    simp_rw [Mor.sum_seq, Mor.seq_sum, Mor.seq_assoc]
    symm
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  rw [factor]
  conv_rhs => rw [← Fintype.card_fin m, ← card_univ]
  exact sum_rank _ _ fun _ => (W.seq.rank_left ..).trans (W.rank_le_tgt _)
