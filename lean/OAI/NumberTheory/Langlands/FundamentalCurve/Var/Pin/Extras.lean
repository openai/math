module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Branch

/-!
Target/price extras.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Pin
open Kite
open scoped ENNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {n : ℕ}
variable {J : Type} [Fintype J]

open FlagChain

omit [Ranked L] [CutOK L] in
lemma capped (F : FlagChain L n) {s : Fin n → ℝ} (hs : Antitone s)
    {B : ℝ} (hB : 0 ≤ B) (hor : ∀ i, 0 ≤ s i ∧ s i ≤ B)
    {d : L → ℝ} {U : ℝ} (z : d ⊥ = 0) (u : ∀ k, d (F.cut k) ≤ U) :
    F.readout d s ≤ B * U := by
  have hu : 0 ≤ U := by simpa [z] using u 0
  have zero : ∑ k, jump s k * U = 0 := by
    simpa [readout] using (F.readout_jump (fun _ => U) s).symm
  cases n with
  | zero => simpa [readout] using mul_nonneg hB hu
  | succ n =>
    have j0 : jump s 0 = -s 0 := by
      rw [jump, Fin.cons_zero, zero_sub,
        show (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc from rfl, Fin.snoc_castSucc]
    have jl : jump s (Fin.last _) = s (Fin.last _) := by
      rw [jump, Fin.snoc_last, sub_zero,
        show Fin.last (n+1) = (Fin.last n).succ from rfl, Fin.cons_succ]
    rw [Fin.sum_univ_succ, j0, neg_mul, neg_add_eq_zero] at zero
    rw [readout_jump, Fin.sum_univ_succ, F.cut_zero, z, mul_zero, zero_add]
    apply le_trans _ (mul_le_mul_of_nonneg_right (hor 0).2 hu)
    rw [zero]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (u _) ?_
    by_cases g : i.succ = Fin.last _
    · rw [g, jl]; exact (hor _).1
    · exact jump_nonneg hs (Fin.succ_ne_zero _) g

def extra (p : ℝ) (t : J → ℝ) (K : J → L) (x : L) :=
  (∑ j, t j * rk (K j ⊓ x)) + (-p) * rk x

variable (p : ℝ) {t : J → ℝ} (ht : ∀ j, 0 ≤ t j) (K : J → L)

lemma extra_zero : extra p t K ⊥ = 0 := by simp [extra]

omit [CutOK L] in
lemma extra_read (F : FlagChain L n) (s) :
    F.readout (extra p t K) s =
      (∑ j, t j * F.bonus s (K j)) + (-p) * F.readout rk s := by
  unfold extra
  rw [add_readout, mul_readout]
  congr 1
  simp only [bonus, readout_jump, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

include ht in
omit [CutOK L] in
lemma extra_lip (x y : L) :
    |extra p t K x - extra p t K y| ≤ rangeCost p t * rdist x y := by
  unfold extra rangeCost
  rw [add_sub_add_comm, add_mul, add_comm (|p| * _), Finset.sum_mul, ← mul_sub]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (ht j)]
    refine mul_le_mul_of_nonneg_left ((abs_rk_sub_le_rdist ..).trans ?_) (ht j)
    have v := rdist_sup_add_rdist_inf (K j) x (K j) y
    rw [rdist_self, zero_add] at v
    exact (le_add_of_nonneg_left (rdist_nonneg ..)).trans v
  · rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (abs_rk_sub_le_rdist ..) (abs_nonneg _)

namespace Bench

variable {b : Bench L} (h : b.Ready)

include h ht in
lemma charge_raw : IsRaw b.reg (b.charged t K) where
  bot := h.good.bot
  top := h.good.top
  zero := by simp [charged, h.horizontal.zero]
  bounded := by
    obtain ⟨M,hm⟩ := h.horizontal.bounded
    exact ⟨M + ∑ j, t j * rk (K j), fun x hx =>
      add_le_add (hm x (h.extends_cut hx))
        (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (rk_mono inf_le_right) (ht j))⟩

omit [CutOK L] in
lemma charge_extra (x) : b.charged t K x - p * rk x = b.h x + extra p t K x := by
  unfold charged extra
  simp_rw [inf_comm x, neg_mul]
  rw [sub_eq_add_neg, add_assoc]

include h ht in
lemma cap_read {F : FlagChain L n} (hf : ∀ k, b.reg (F.cut k))
    {s} (hs : Antitone s) {B : ℝ} (hB : 0 ≤ B)
    (hor : ∀ i, 0 ≤ s i ∧ s i ≤ B) :
    F.readout (fun x => b.h x + extra p t K x) s ≤
      B * rawProfit b.reg (b.charged t K) p := by
  refine capped F hs hB hor (by rw [h.horizontal.zero, extra_zero, add_zero]) fun k => ?_
  rw [← charge_extra]
  exact (charge_raw ht K h).net_le (hf _) p

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Bench
