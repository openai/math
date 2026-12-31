module

public import OAI.NumberTheory.Langlands.Recording.SP.Edge
import OAI.NumberTheory.Langlands.Score.WidthBounds
import OAI.NumberTheory.Langlands.Score.WidthSupport
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Select a palette by leave-one-out
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Recording

open Equiv bipro
open scoped Ac

namespace SP

open Probability.Langlands
open scoped BigOperators
universe u

open Score Finset

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Switch marking a missing element and deleting a marked element. -/
private theorem layers (k : ℕ) (f : Finset I → I → ℝ) :
    (∑ A ∈ univ.powersetCard k, ∑ i ∈ Aᶜ, f A i) =
      ∑ B ∈ univ.powersetCard (k+1), ∑ i ∈ B, f (B.erase i) i := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩) (fun y _ => ⟨y.1.erase y.2, y.2⟩)
    ?_ ?_ ?_ ?_ ?_
  all_goals rintro ⟨A,i⟩ h
  all_goals simp only [mem_sigma,mem_powersetCard,subset_univ,true_and,mem_compl] at h ⊢
  · simp [card_insert_of_notMem h.2,h.1]
  · simp [card_erase_of_mem h.2,h.1]
  · simp [erase_insert h.2]
  · simp [insert_erase h.2]
  · simp [erase_insert h.2]

private theorem loo {k : ℕ} (hk : k ≤ Fintype.card I) {H δ : ℝ} (hd : 0 ≤ δ)
    (hh : (Fintype.card I : ℝ) ≤ H * (k+1)) (g : Finset I → I → ℝ)
    (hc : ∀ A, ∑ i ∈ A, (g (A.erase i) i - g A i) ≤ δ)
    (hs : ∀ A : Finset I, A.card = k → (2*H + 1)*δ ≤ ∑ i, g A i) :
    ∃ A, δ ≤ ∑ i ∈ A, g A i := by
  by_contra! lt
  let fee := 2*δ/(k+1)
  have k1 : (0:ℝ) < k+1 := by positivity
  have eq : (k+1)*fee = 2*δ := mul_div_cancel₀ _ k1.ne'
  have bound A : ((Aᶜ : Finset I).card : ℝ)*fee ≤ H*(2*δ) := by
    rw [← eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_univ _)).trans hh)
      (by unfold fee; positivity)
  have ne : ((univ : Finset I).powersetCard k).Nonempty := by
    rw [← card_pos,card_powersetCard,card_univ]
    exact Nat.choose_pos hk
  have pos : 0 < ∑ A ∈ univ.powersetCard k, ∑ i ∈ Aᶜ, (g A i - fee) := by
    refine sum_pos (fun A h => ?_) ne
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    linarith only [lt A,bound A,sum_add_sum_compl A (g A),hs A (mem_powersetCard.mp h).2]
  rw [layers k (fun A i => g A i - fee)] at pos
  refine pos.not_ge (sum_nonpos fun B h => ?_)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,(mem_powersetCard.mp h).2,Nat.cast_add,Nat.cast_one,eq]
  have c := hc B
  rw [sum_sub_distrib] at c
  linarith only [c,lt B]

variable {S : Type} [Fintype S] {C : Ac.{u}} [Abel C] [Measured C] [LengthComplete C] {X : S → C}
    (p : S → Perm I)

omit [DecidableEq I] in
private theorem strand_bound {F G : Score (Sb (bipro X))} (hf : F.L2) (hg : G.L2)
    (o l : LinearOrder S) (b : I × I → Bool) (i : I) :
    (∑ s, strand p b i s * (G.support l s - G.support o s)) -
      ∑ s, strand p b i s * (F.support l s - F.support o s) ≤
      2 / √(Fintype.card I : ℝ) * F.nd1 G := by
  have h s : |strand p b i s| ≤ 1 / √(Fintype.card I : ℝ) := by
    rw [strand,abs_div,abs_bipolar,abs_of_nonneg (Real.sqrt_nonneg _)]
  have bd k := abs_le.mp (abs_sub_sum_mul_support_le hf.l1 hg.l1 k (by positivity) h)
  simp only [mul_sub,sum_sub_distrib]
  simp only [div_eq_mul_inv] at bd ⊢
  linarith only [(bd l).1,(bd o).2]

theorem selector {k : ℕ} (hk : k ≤ Fintype.card I) {H δ : ℝ} (hd : 0 ≤ δ)
    (hh : (Fintype.card I : ℝ) ≤ H * (k+1))
    (F : Finset I → Score (Sb (bipro X))) (hf : ∀ A, (F A).L2)
    (hc : ∀ A, 2 / √(Fintype.card I : ℝ) * (∑ i ∈ A, (F A).nd1 (F (A.erase i))) ≤ δ)
    (hs : ∀ A : Finset I, A.card = k → (2*H + 1)*δ ≤ (F A).raWidth (edge p univ)) :
    ∃ A, δ ≤ (F A).raWidth (edge p A) := by
  choose o l he using fun b => exists_width_eq (X:=X) (raCharge (edge p univ) b)
  let coef A b s := (F A).support (l b) s - (F A).support (o b) s
  let g A i := 𝔼 b, ∑ s, strand p b i s * coef A b s
  have form A U : ∑ i ∈ U, g A i =
      𝔼 b, ∑ s, raCharge (edge p U) b s * coef A b s := by
    unfold g
    rw [← expect_sum_comm]
    refine expect_congr rfl fun b _ => ?_
    rw [sum_comm]
    simp only [edge_charge,sum_mul]
  have low (A : Finset I) (ha : A.card = k) : (2*H+1)*δ ≤ ∑ i, g A i := by
    rw [form]
    exact (hs A ha).trans_eq (expect_congr rfl fun b _ => he b _ (hf A))
  have cost A : ∑ i ∈ A, (g (A.erase i) i - g A i) ≤ δ := by
    apply le_trans _ (hc A)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold g
    rw [← expect_sub_distrib, ← Fintype.expect_const (ι:=I × I → Bool)
        (2 / √(Fintype.card I : ℝ) * _)]
    exact expect_le_expect fun b _ => strand_bound p (hf _) (hf _) (o b) (l b) b i
  obtain ⟨A,h⟩ := loo hk hd hh g cost low
  rw [form] at h
  exact ⟨A,h.trans (expect_le_expect fun b _ => le_width (hf A) (o b) (l b) _)⟩

end OAI.NumberTheory.Langlands.Recording.SP
