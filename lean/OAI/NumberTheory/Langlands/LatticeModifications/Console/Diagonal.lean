module

public import OAI.NumberTheory.Langlands.LatticeModifications.Console.BudgetAPI
public import OAI.NumberTheory.Langlands.GenerationAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Console.Funds
import OAI.NumberTheory.Langlands.UFrame.Saturation
import Mathlib.Data.Finset.Preimage
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# Tight budget allocation by a slow diagonal
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Console
open Filter

namespace Funds

variable {α β : Type}

private def slack (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private theorem slack_pos (n) : 0 < slack n :=
  one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
private theorem decreasing : StrictAnti slack :=
  fun _ _ h => one_div_lt_one_div_of_lt
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
    (by simpa using h)

private def shelf (c : β ↪ ℕ) (n : ℕ) : Finset β :=
  (Finset.range n).preimage c c.injective.injOn
private theorem mem (c : β ↪ ℕ) (n : ℕ) (b : β) :
    b ∈ shelf c n ↔ c b < n := by simp [shelf]

private theorem mono (c : β ↪ ℕ) {m n} (h : m ≤ n) : shelf c m ⊆ shelf c n :=
  fun _ a => (mem ..).mpr (lt_of_lt_of_le ((mem ..).mp a) h)

private theorem paydown (c : β ↪ ℕ) {m n} (h : m ≤ n)
    (d : β → ℝ) (hd : ∀ b ∈ shelf c n, m ≤ c b →
      d b ≤ slack (c b) - slack (c b + 1)) :
    ∑ b ∈ shelf c n, d b - ∑ b ∈ shelf c m, d b ≤ slack m - slack n := by
  classical
  let s := shelf c n \ shelf c m
  have sub : s.image c ⊆ Finset.Ico m n := by
    simp only [s, Finset.subset_iff, Finset.mem_image, Finset.mem_sdiff, mem, not_lt,
      Finset.mem_Ico]
    rintro _ ⟨b,⟨p,q⟩,rfl⟩; exact ⟨q,p⟩
  rw [← Finset.sum_sdiff_eq_sub (mono c h), ← neg_sub, ← Finset.sum_Ico_sub slack h,
    ← Finset.sum_neg_distrib]
  simp only [neg_sub]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => sub_nonneg.mpr (decreasing (Nat.lt_succ_self _)).le))
  rw [Finset.sum_image c.injective.injOn]
  refine Finset.sum_le_sum fun b hb => ?_
  obtain ⟨p,q⟩ := Finset.mem_sdiff.mp hb
  exact hd b p (le_of_not_gt fun e => q ((mem ..).mpr e))

private theorem code [Countable β] : Nonempty (β ↪ ℕ) := by
  obtain ⟨f,h⟩ := Countable.exists_injective_nat β
  exact ⟨⟨f,h⟩⟩

variable {G : Type} [AddCommGroup G] (c : α ↪ ℕ) (d : β ↪ ℕ)

section
variable {B : Bench} {W : Heart} {R : Graded B.N G} {e : B.Eye W}
variable (x : α → Pkt B.N G) (y : β → Pkt B.N G) (K : α → β → ℝ) (r : β → ℝ)

private structure Pays (n : ℕ) (S : Screen R e) : Prop where
  fund (b : β) : d b < n → S.Funded (y b)
  min (X) : ∑ b ∈ shelf d n, due S y r X b ≤ len S.H.C X
  ceiling (a b) : c a < n → d b < n → due S y r (S.j (x a)) b ≤ r b * K a b
  max (a) : c a < n →
    len S.H.C (S.j (x a)) - ∑ b ∈ shelf d n, due S y r (S.j (x a)) b ≤ slack n

private theorem finite_pay [GenerationAPI] (h : Live e) (n : ℕ) (pos : ∀ b, 0 < r b)
    (small : ∀ b a, c a < d b → r b * K a b ≤ slack (d b) - slack (d b + 1))
    (lim : ∀ a ∈ shelf c n, ∀ b ∈ shelf d n,
      B.rank (((x a).mul (y b)).val R) ≤ K a b) :
    ∃ S : Screen R e, ∀ m ≤ n, Pays c d x y K r m S := by
  obtain ⟨S,f,g,k⟩ := purchase R h (shelf c n) (shelf d n) x y r pos (slack_pos n)
  have ceil a b ha hb : due S y r (S.j (x a)) b ≤ r b * K a b :=
    mul_le_mul_of_nonneg_left ((eval S h _ _ (f b hb)).le.trans (lim a ha b hb)) (pos b).le
  refine ⟨S,fun m hm => ⟨fun b hb => f _ ((mem ..).mpr (hb.trans_le hm)), fun X => ?_,
    fun a b ha hb => ceil a b ((mem ..).mpr (ha.trans_le hm)) ((mem ..).mpr (hb.trans_le hm)),
    fun a ha => ?_⟩⟩
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (mono d hm)
      (fun b _ _ => mul_nonneg (pos b).le ((len _).nonneg _))).trans (g X)
  · have an := (mem ..).mpr (ha.trans_le hm)
    have b := paydown d hm (due S y r (S.j (x a))) fun b bn bm =>
      (ceil a b an bn).trans (small b a (ha.trans_le bm))
    linarith only [k a an, b]

end

variable {I : Type} (U : UFrame I)
variable {B : I → Bench} {W : I → Heart} {R : ∀ i, Graded (B i).N G}
variable {e : ∀ i, (B i).Eye (W i)}

private theorem tight
    (S : ∀ i, Screen (R i) (e i))
    (x : α → ∀ i, Pkt (B i).N G) (y : β → ∀ i, Pkt (B i).N G)
    (K : α → β → ℝ) (r : β → ℝ) (pos : ∀ b, 0 < r b)
    (h : ∀ n, ∀ᶠ i in U.f, Pays c d (x · i) (y · i) K r n (S i)) :
    Tight U S x y := by
  refine ⟨fun b => ?_, fun a => ?_, fun s ε he => ?_⟩
  · refine ⟨(h (d b + 1)).mono fun i hi => hi.fund _ (by simp), (r b)⁻¹, ?_⟩
    filter_upwards [h (d b + 1)] with i hi X
    rw [le_inv_mul_iff₀ (pos b)]
    apply le_trans _ (hi.min _)
    exact Finset.single_le_sum (f := due (S i) (y · i) r X)
      (fun b _ => mul_nonneg (pos _).le ((len _).nonneg _)) ((mem ..).mpr (by simp))
  · let n := c a + 1
    refine ⟨slack n + ∑ b ∈ shelf d n, r b * K a b, (h n).mono fun i hi => ?_⟩
    refine (sub_le_iff_le_add.mp (hi.max a (Nat.lt_succ_self _))).trans ?_
    exact add_le_add le_rfl (Finset.sum_le_sum fun b hb =>
      hi.ceiling a b (Nat.lt_succ_self _) ((mem ..).mp hb))
  · obtain ⟨m,hm⟩ := exists_nat_one_div_lt he
    let n := max m (s.sup c + 1)
    have sn : slack n ≤ ε := (decreasing.antitone (le_max_left _ _)).trans hm.le
    exact ⟨shelf d n, r, fun b => (pos b).le,
      (h n).mono fun i hi => ⟨fun X => sub_nonneg.mpr (hi.min X),
        fun a ha => (hi.max a (lt_of_lt_of_le
          (Nat.lt_succ_of_le (Finset.le_sup (f := ⇑c) ha)) (le_max_right ..))).trans sn⟩⟩

end Funds

open Funds in
public theorem proveBudget [GenerationAPI] : BudgetLaw where
  allocate {I} U _ {G} _ {B W} R {e} h {α β} _ _ x y bound := by
    obtain ⟨c⟩ := code (β := α)
    obtain ⟨d⟩ := code (β := β)
    choose K k using bound
    choose r pos small using fun b => cheap (shelf c (d b)) (K · b)
      (sub_pos.mpr (decreasing (Nat.lt_succ_self (d b))))
    let one i n := finite_pay (R := R i) c d (x · i) (y · i) K r (h i) n pos
      (fun b a ab => small b a ((mem ..).mpr ab))
    have instN (i) : Nonempty (Screen (R i) (e i)) := by
      obtain ⟨S,_⟩ := one i 0 (by simp [mem])
      exact ⟨S⟩
    have fin n : ∀ᶠ i in U.f, ∃ S : Screen (R i) (e i),
        ∀ m < n, Pays c d (x · i) (y · i) K r m S := by
      have ev : ∀ᶠ i in U.f, ∀ a ∈ shelf c n, ∀ b ∈ shelf d n,
          (B i).rank (((x a i).mul (y b i)).val (R i)) ≤ K a b :=
        (eventually_all_finset _).mpr fun a _ => (eventually_all_finset _).mpr fun b _ => k a b
      filter_upwards [ev] with i hi
      obtain ⟨S,p⟩ := one i n hi
      exact ⟨S,fun m hm => p m hm.le⟩
    obtain ⟨S,H⟩ := U.saturation_nat
      (P := fun i n (S : Screen (R i) (e i)) => Pays c d (x · i) (y · i) K r n S) fin
    exact ⟨S,tight c d U S x y K r pos H⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Console
