module

public import OAI.NumberTheory.Langlands.WinDefs
import OAI.NumberTheory.Langlands.Win.WinLaw
import OAI.NumberTheory.Langlands.AbelSbBasic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
Staircase argument for two flags.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

private theorem lattice_stair {L : Type*} [Lattice L] [IsModularLattice L]
    (V B : ℝ → L) {a b δ : ℝ} (ab : a ≤ b) (hd : 0 < δ) (U T : L)
    (v : ∀ {p q}, a ≤ p → p ≤ q → q ≤ b → V p ≤ V q)
    (f : ∀ {p q}, a ≤ p → p ≤ q → q ≤ b → B q ≤ B p)
    (bot : V a ≤ T) (top : U ≤ V b)
    (cut : ∀ {p}, a ≤ p → p ≤ b → U ≤ V p ⊔ B p)
    (test : ∀ {p q}, a ≤ p → p ≤ q → q ≤ b → q - p ≤ δ → V q ⊓ B p ≤ T) :
    U ≤ T := by
  suffices ∀ (n : ℕ) {p}, a ≤ p → p ≤ b → b-p ≤ n*δ → U ≤ V p ⊔ (T ⊓ B p) by
    obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/δ)
    exact (this n le_rfl ab ((div_lt_iff₀ hd).mp hn).le).trans (sup_le bot inf_le_left)
  intro n
  induction n with
  | zero =>
    intro p _ pb h
    simp only [Nat.cast_zero, zero_mul, sub_nonpos] at h
    rw [pb.antisymm h]
    exact le_sup_of_le_left top
  | succ n ih =>
    intro p ap pb h
    let q := min b (p+δ)
    have pq : p ≤ q := le_min pb (le_add_of_nonneg_right hd.le)
    have qb : q ≤ b := min_le_left ..
    have qp : q-p ≤ δ := sub_le_iff_le_add'.mpr (min_le_right ..)
    have small : b-q ≤ n*δ := by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
      rw [Nat.cast_succ, add_mul, one_mul] at h
      exact le_min (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hd.le)) (by linarith)
    have late : U ≤ T ⊓ B q ⊔ V q := by
      rw [sup_comm]; exact ih (ap.trans pq) qb small
    apply (le_inf (cut ap pb) late).trans
    rw [sup_inf_assoc_of_le _ (le_sup_of_le_right (v ap pq qb))]
    apply sup_le_sup_left
    refine le_inf ?_ inf_le_left
    rw [inf_comm, sup_inf_assoc_of_le _ (inf_le_right.trans (f ap pq qb))]
    exact sup_le inf_le_left (test ap pq qb qp)

variable {C : Ac} [Abel C] {X : Win C} {Y : ℝ → Win C}

theorem stair (f : ∀ p, Mor X (Y p)) {a b δ : ℝ} (ab : a ≤ b) (hd : 0 < δ)
    (U T : Sb (X a b))
    (ex : Win.Exact X)
    (stats : ∀ {p}, a ≤ p → p ≤ b → Win.Exact (Y p) ∧ ((f p).seg a p).Epic)
    (chain : ∀ {p q}, a ≤ p → p ≤ q → q ≤ b →
      ((f q).seg a b).ker ≤ ((f p).seg a b).ker)
    (cut : ∀ {p}, a ≤ p → p ≤ b → (X.ch a b p b).push U ≤ ((f p).seg p b).ker)
    (test : ∀ {p q}, a ≤ p → p ≤ q → q ≤ b → q - p ≤ δ →
      (X.ch a q a b).push ((f p).seg a q).ker ≤ T) :
    U ≤ T := by
  refine lattice_stair (fun p => (X.ch a p a b).range) _ ab hd U T ?_ chain ?_ ?_ ?_ ?_
  · intro p q ap pq qb
    rw [← X.ch_trans (le_refl a) pq le_rfl qb, Mor.range_seq]
    exact Mor.push_le_range ..
  · rw [ex.ch_zero le_rfl ab le_rfl, Mor.range_zero]
    exact bot_le
  · rw [X.ch_self, Mor.range_aid]
    exact le_top
  · intro p ap pb
    obtain ⟨e, epi⟩ := stats ap pb
    rw [← Mor.pull_push, ← Mor.range_seq, (f p).seg_nat le_rfl pb, Mor.range_seq, epi.range,
      Mor.push_top, (e.cut ap pb).exact.range, ← Mor.ker_seq, ← (f p).seg_nat ap le_rfl,
      Mor.ker_seq]
    exact Mor.push_le_iff.mp (cut ap pb)
  · intro p q ap pq qb δ'
    rw [inf_comm, ← Mor.push_pull, ← Mor.ker_seq, (f p).seg_nat le_rfl qb, Mor.ker_seq,
      ((stats ap (pq.trans qb)).1.monic a qb).ker, Mor.pull_bot]
    exact test ap pq qb δ'

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
