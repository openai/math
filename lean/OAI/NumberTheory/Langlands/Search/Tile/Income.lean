module

public import OAI.NumberTheory.Langlands.Search.Tile.Weights

/-!
# Marker income

A paint block spends between lo and hi of relative rank. This keeps the variance
parameter uniformly near its target: rotating the marker positions and averaging
over each history cell, we see a copy of the simplex bump on the face up to losses
from the decision region and the age cutoff.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open scoped BigOperators

/-- Permitted budget window for each of `k+1` blocks. -/
def lo (k : ℕ) : ℝ := 1 / (k + 3)
def hi (k : ℕ) : ℝ := 1 / (k + 2)

lemma lo_pos (k : ℕ) : 0 < lo k := by unfold lo; positivity
lemma hi_pos (k : ℕ) : 0 < hi k := by unfold hi; positivity

lemma lo_lt (k : ℕ) : lo k < hi k :=
  one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- Number of strata. -/
def strata (n : ℕ) : ℝ := (N n : ℝ) ^ 3

lemma strata_pos (n : ℕ) : 0 < strata n := pow_pos (Nat.cast_pos.mpr (N_pos _)) _

lemma strata_card (n : ℕ) : (Fintype.card (Θ n) : ℝ) = strata n := by
  simp [Θ, strata]

variable {g n k : ℕ} {a : Ax g}

def Panel.spend (P : Panel g n k a) (z : Zoom g n a) (j : Fin (k+1)) : ℝ :=
  strata n * ∑ o, (z.shape (P.stamp (j,o))).area

def Kit.Flush (K : Kit g n k a) : Prop :=
  ∀ A j, (K.panel A).spend K.zoom j ∈ Set.Icc (lo k) (hi k)

def Kits.Flush (K : Kits g n k) : Prop := ∀ a, (K a).Flush

/-! ### Face average on live cells -/

def faceHi (a : Ax g) (b : Bin n) (x : Cell g n) :=
  mask (Live a.val b x) * face a x ^ 2

def faceLo (a : Ax g) (b : Bin n) (x : Cell g n) :=
  mask (Live a.val b x) * max (face a x ^ 2 - 2 / B n) 0

lemma faceHi_nonneg (a : Ax g) (b : Bin n) (x) : 0 ≤ faceHi a b x :=
  mul_nonneg (mask_nonneg _) (sq_nonneg _)

lemma faceLo_nonneg (a : Ax g) (b : Bin n) (x) : 0 ≤ faceLo a b x :=
  mul_nonneg (mask_nonneg _) (le_max_right ..)

lemma faceHi_le (a : Ax g) (b : Bin n) (x) : faceHi a b x ≤ faceLo a b x + 2 / B n := by
  by_cases hl : Live a.val b x
  · rw [faceHi, faceLo, mask_pos hl, one_mul, one_mul]
    exact sub_le_iff_le_add.mp (le_max_left ..)
  rw [faceHi, mask_neg hl, zero_mul]
  exact add_nonneg (faceLo_nonneg ..) (by positivity)

open Function

private lemma face_update_age (x : Cell g n) (u : Square g n 0) :
    face a (update x 0 u) = face a (update x 0 (0, u.2)) := by
  have e (i : Ax g) :
      (update x 0 u i).2 = (update x 0 (0,u.2) i).2 := by
    by_cases h : i = 0
    · subst i; simp
    simp [h]
  simp only [face, partialBump, e]

lemma one_le_spread (a : Ax g) : 1 ≤ spread a := by
  unfold spread
  split <;> norm_num

lemma spread_pos (a : Ax g) : 0 < spread a :=
  zero_lt_one.trans_le (one_le_spread _)

lemma avg_face_or (a : Ax g) (s : Win g n) :
    (𝔼 x, mask (a = 0 ∨ Swath s x) * face a x ^ 2) =
      (spread a / 2) * 𝔼 x : Cell g n, face a x ^ 2 := by
  cases a using Fin.cases with
  | zero => simp
  | succ i =>
    simp only [i.succ_ne_zero, false_or, Swath]
    rw [avg_col _ _ (fun x y => face i.succ (update x 0 (0,y)) ^ 2)
      (fun x u => congrArg (· ^ 2) (face_update_age x u)), swath_card, spread_succ]
    have := M_pos' g n
    field_simp

private lemma live_or {s : Win g n} {x : Cell g n} (h : Live a.val s.1 x) :
    a = 0 ∨ Swath s x := by
  cases a using Fin.cases
  · left; rfl
  · right; exact core_subset s (h 0 (Nat.succ_pos _)).2

lemma avg_faceHi (a : Ax g) (s : Win g n) :
    (𝔼 x, faceHi a s.1 x) ≤ spread a / 2 * (2 / (g+2).factorial) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (face_est n a).1
    (div_nonneg (spread_pos _).le (by norm_num)))
  rw [← avg_face_or a s]
  exact avg_mono fun x => mul_le_mul_of_nonneg_right (mask_mono live_or) (sq_nonneg _)

def faceError (g n : ℕ) : ℝ :=
  g / (M g n : ℝ) + 2 * ((g+2) / B n + 2 / B n)

lemma avg_faceLo (a : Ax g) (s : Win g n) :
    spread a / 2 * (2 / (g+2).factorial - faceError g n) ≤ 𝔼 x, faceLo a s.1 x := by
  have aux (x : Cell g n) :
      mask (a = 0 ∨ Swath s x) * face a x ^ 2 ≤
        mask (Swath s x ∧ ¬ Center s.1 x) + (faceLo a s.1 x + 2 / B n) := by
    refine le_trans ?_ (add_le_add le_rfl (faceHi_le a s.1 x))
    by_cases ho : a = 0 ∨ Swath s x
    swap
    · rw [mask_neg ho, zero_mul]; exact add_nonneg (mask_nonneg _) (faceHi_nonneg ..)
    rw [mask_pos ho, one_mul]
    by_cases hl : Live a.val s.1 x
    · rw [faceHi, mask_pos hl, one_mul]
      exact le_add_of_nonneg_left (mask_nonneg _)
    have hs : Swath s x := ho.resolve_left (by rintro rfl; exact hl Live.zero)
    rw [mask_pos (show Swath s x ∧ ¬ Center s.1 x from ⟨hs, fun hc => hl hc.live⟩)]
    exact (pow_le_one₀ (face_nonneg ..) (face_le ..)).trans
      (le_add_of_nonneg_right (faceHi_nonneg ..))
  have h := avg_mono aux
  rw [avg_face_or, Finset.expect_add_distrib, Finset.expect_add_distrib,
    Fintype.expect_const] at h
  unfold faceError
  linarith only [h, avg_lost s,
    mul_le_mul_of_nonneg_left (face_est n a).2 (spread_pos a).le,
    mul_le_mul_of_nonneg_right (one_le_spread a)
      (show 0 ≤ ((g:ℝ)+2) / B n + 2 / B n from by positivity)]

/-! ### Averaging one cell-coordinate at fixed history -/

def Panel.tickets (P : Panel g n k a) (j : Fin (k+1)) (u : Square g n a) : ℝ :=
  ∑ o, mask (u ∈ (P.stamp (j,o)).squares)

private lemma sum_mask_set {ι : Type} [Fintype ι] (s : Set ι) :
    (∑ i, mask (i ∈ s)) = (s.ncard : ℝ) := by
  classical
  simp [mask, Set.ncard_eq_toFinset_card']

lemma Panel.OK.avg_tickets {P : Panel g n k a} {z : Zoom g n a}
    (h : P.OK z) (j) :
    (strata n * (z.vol * spread a)) * (𝔼 u, P.tickets j u) = P.spend z j := by
  rw [Fintype.expect_eq_sum_div_card, ← z.unit_mul_card, ← mul_assoc,
    mul_assoc, mul_div_cancel₀ _ (by positivity)]
  unfold spend tickets
  rw [Finset.sum_comm]
  simp only [mul_assoc, z.area (h.stamp _), ← Finset.mul_sum, sum_mask_set]

namespace Kits
variable {K : Kits g n k} {c : ℝ}
variable (h : K.Ready c) (hf : K.Flush)
include h

lemma Ready.slice (b : Bin n) (j) (x) (u : Square g n a) :
    let t := ((K a).sheet b x).tickets j u
    let y := K.content b a j (update x a u)
    t * faceLo a b x ≤ y ∧ y ≤ t * faceHi a b x := by
  dsimp only [Panel.tickets, content, faceLo, faceHi]
  rw [Finset.sum_mul, Finset.sum_mul]
  apply And.imp (Finset.sum_le_sum) (Finset.sum_le_sum)
  rw [← forall_and]

  intro o
  rw [← forall_and]
  intro _
  have ha : Here a.val b b (update x a u) x := ⟨fun _ => rfl, Agree.update _ _⟩
  have e : (K a).Mark (j,o) b (update x a u) ↔
      u ∈ (((K a).sheet b x).stamp (j,o)).squares ∧ Live a.val b x := by
    rw [Kit.Mark, (K a).sheet_congr ha, ha.live, update_self, and_comm]
  rw [← mul_assoc, ← mul_assoc, ← mask_and, ← e, ← face_update x a u]
  constructor
  · exact mask_mul_le fun hm => max_le
      (sub_le_iff_le_add.mpr (face_sq_le ((h a).initial hm))) (sq_nonneg _)
  · exact mask_mul_le fun _ => pow_le_pow_left₀ (ψ_nonneg _) (ψ_le_face ..) _

include hf

lemma Ready.fiber (b : Bin n) (j) (x) :
    (strata n * ((K a).zoom.vol * spread a)) *
      (𝔼 u, K.content b a j (update x a u)) ∈
      Set.Icc (lo k * faceLo a b x) (hi k * faceHi a b x) := by
  have hs : ((K a).sheet b x).spend (K a).zoom j ∈ Set.Icc (lo k) (hi k) :=
    hf a _ j
  rw [← ((h a).sheet b x).avg_tickets] at hs
  have hp := mul_pos (strata_pos n) (mul_pos (h a).zoom.vol_pos (spread_pos a))
  constructor
  · refine (mul_le_mul_of_nonneg_right hs.1 (faceLo_nonneg ..)).trans ?_
    rw [mul_assoc, Finset.expect_mul]
    exact mul_le_mul_of_nonneg_left (avg_mono fun u => (h.slice b j x u).1) hp.le

  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hs.2 (faceHi_nonneg ..))
    rw [mul_assoc _ (𝔼 _, _) (faceHi _ _ _), Finset.expect_mul]
    exact mul_le_mul_of_nonneg_left (avg_mono fun u => (h.slice b j x u).2) hp.le

lemma Ready.content_budget (s : Win g n) (a : Ax g) (j) :
    (strata n * ((K a).zoom.vol * spread a)) *
      (𝔼 x, K.content s.1 a j x) ∈
      Set.Icc
        (lo k * (spread a / 2 * (2 / (g+2).factorial - faceError g n)))
        (hi k * (spread a / 2 * (2 / (g+2).factorial))) := by
  rw [← avg_update _ a, Finset.mul_expect]
  constructor
  · refine (mul_le_mul_of_nonneg_left (avg_faceLo a s) (lo_pos _).le).trans ?_
    rw [Finset.mul_expect]
    exact avg_mono fun x => (h.fiber hf s.1 j x).1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (avg_faceHi a s) (hi_pos _).le)
    rw [Finset.mul_expect]
    exact avg_mono fun x => (h.fiber hf s.1 j x).2

/-- After normalizing, variance is squeezed between constants up to small
finite-mesh errors. -/
lemma Ready.income (hs : 0 < second g n) (s : Win g n) (a : Ax g) (i) :
    K.var s.1 a i * second g n * T g n * (K a).zoom.vol * strata n ∈
      Set.Icc
        (lo k * (2 / (g+2).factorial - faceError g n))
        (hi k * (2 / (g+2).factorial)) := by
  rw [var]
  have := T_pos' g n
  rw [show 2 / second g n / T g n * (𝔼 x, K.content s.1 a i.1.castSucc x) *
    second g n * T g n = 2 * (𝔼 x, K.content s.1 a i.1.castSucc x) by field_simp]
  obtain ⟨hl, hr⟩ := h.content_budget hf s a i.1.castSucc

  constructor
  · apply le_of_mul_le_mul_left _ (spread_pos a)
    linarith only [hl]
  · apply le_of_mul_le_mul_left _ (spread_pos a)
    linarith only [hr]

end Kits
end OAI.NumberTheory.Langlands.Search.Tile
