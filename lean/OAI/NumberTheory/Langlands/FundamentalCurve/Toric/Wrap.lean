module

public import OAI.NumberTheory.Langlands.FinLaw.Map
import Mathlib.Tactic.Linarith

/-!
# Rare wraps on a finite circle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open FinLaw
variable {A B ι : Type} (p : FinLaw A)

lemma prob_cover [Fintype ι] (s : Set A) (e : ι → Set A)
    (h : ∀ a ∈ s, ∃ j, a ∈ e j) :
    p.prob s ≤ ∑ j, p.prob (e j) := by
  unfold FinLaw.prob
  rw [← expect_sum]
  apply expect_mono
  intro a _
  have nn j : 0 ≤ (e j).indicator (fun _ => (1:ℝ)) a := by
    unfold Set.indicator; split <;> norm_num
  by_cases ha : a ∈ s
  · obtain ⟨j,hj⟩ := h a ha
    apply le_trans _ (Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ j))
    rw [Set.indicator_of_mem ha, Set.indicator_of_mem hj]
  · rw [Set.indicator_of_notMem ha]
    exact Finset.sum_nonneg fun j _ => nn j

lemma prob_prod_snd (q : FinLaw B) (s : Set (A × B)) :
    (p.prod q).prob s = q.expect (fun b => p.prob {a | (a,b) ∈ s}) := by
  unfold FinLaw.prob
  rw [expect_prod']
  rfl


private lemma wrap_pos (r : A → ℝ) {M : ℝ} (hM : 0 < M) (hb : ∀ a, -M < r a)
    (gap : ∀ a, r a ≠ 0 → M ≤ |r a|) (s : Set A) (hs : ∀ a ∈ s, r a ≠ 0) :
    p.prob s ≤ p.expect r / M := by
  rw [le_div_iff₀ hM, FinLaw.prob, ← expect_mul_const]
  apply expect_mono
  intro a _
  by_cases ha : r a = 0
  · have hn : a ∉ s := fun h => hs a h ha
    rw [Set.indicator_of_notMem hn, zero_mul, ha]
  · have le := (le_abs.mp (gap a ha)).resolve_right (by linarith [hb a])
    by_cases h : a ∈ s
    · simpa only [Set.indicator_of_mem h, one_mul] using le
    · rw [Set.indicator_of_notMem h,zero_mul]
      exact hM.le.trans le


lemma prob_wrap (f g : A → ℝ) (δ : ℝ) {M : ℝ} (hM : 0 < M)
    (mean : p.expect f = p.expect g) (spread : ∀ a, |f a - g a| < M)
    (gap : ∀ a, g a ≠ f a + δ → M ≤ |f a + δ - g a|)
    (s : Set A) (hs : ∀ a ∈ s, g a ≠ f a + δ) :
    p.prob s ≤ |δ| / M := by
  let r a := f a + δ - g a
  have gp a : r a ≠ 0 → M ≤ |r a| := fun h => gap a (sub_ne_zero.mp h).symm
  have nz a ha : r a ≠ 0 := sub_ne_zero.mpr (hs a ha).symm
  have e : p.expect r = δ := by
    rw [expect_sub,expect_add,expect_const,mean,add_sub_cancel_left]
  obtain h|h := le_total 0 δ
  · rw [abs_of_nonneg h, ← e]
    exact wrap_pos p r hM (fun a => by dsimp [r]; linarith [(abs_lt.mp (spread a)).1])
      gp _ nz
  · rw [abs_of_nonpos h, ← e, ← expect_neg]
    apply wrap_pos p _ hM
    · intro a; dsimp [r]; linarith [(abs_lt.mp (spread a)).2]
    · intro a; simpa using gp a
    · intro a ha; simpa using nz a ha


end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
