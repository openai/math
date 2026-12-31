module

public import OAI.NumberTheory.Langlands.Pencil.PencilEstimate
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Co-countable scalar pencil -/

public section

namespace OAI.NumberTheory.Langlands.Pencil

open scoped Ac

theorem cocountable {C : Ac} [Abel C] [Measured C]
    {X : C} {d : ℕ} (s : Fin d → Mor X X)
    (hm : JointMono s) (hc : ∀ i j, Commute (s i) (s j))
    {K : Type*} (t : K → Mor X X)
    (hd : ∀ a b, a ≠ b → (t a - t b).Monic)
    (ht : ∀ a b, Commute (t a) (t b))
    (hts : ∀ a i, Commute (t a) (s i)) :
    Set.Countable {a : K | ¬ IsUnit (∑ i : Fin d, t a ^ (i : ℕ) * s i)} := by
  let p (a : K) := ∑ i : Fin d, t a ^ (i : ℕ) * s i
  have k (a b) : Commute (p a) (p b) := by
    refine Commute.sum_left _ _ _ (fun i _ => Commute.sum_right _ _ _ (fun j _ => ?_))
    exact (((ht a b).pow_pow ..).mul_right ((hts a j).pow_left _)).mul_left
      (((hts b i).symm.pow_right _).mul_right (hc i j))
  have summable : Summable (fun a => (len C).sb (p a).ker) :=
    summable_of_sum_le (fun _ => (len C).sb_nonneg _)
      (estimate (len C) (E := fun _ => X) (fun _ => p) (fun _ a b => (k b a).eq)
        (fun _ => s) (fun _ => hm) (fun _ => t) (fun _ => hd) (fun _ => ht) (fun _ _ => rfl))
  apply summable.countable_support.mono
  intro a h h'
  apply h
  change IsUnit (p a)
  rw [Mor.isUnit_iff, (len_faithful _).isIso_iff, and_self, ← (len_faithful _).monic_iff,
      Mor.monic_iff_ker, ← (len_faithful _).sb_eq_zero]
  exact h'
