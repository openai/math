module

public import OAI.NumberTheory.Langlands.Transverse.Stair
import OAI.NumberTheory.Langlands.Transverse.StairTile
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Staircase recurrence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

variable {X Y : C} {B : ℕ → C}

/-- Spectator mass (and tolerance) for the approximate projection at step n. -/
def toll (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

lemma toll_pos (n : ℕ) : 0 < toll n :=
  one_div_pos.mpr (by positivity)

lemma toll_eq (n : ℕ) : ((n : ℝ) + 1) * toll n = 1 := by
  rw [toll, one_div, mul_inv_cancel₀ (by positivity)]

/-- An amplified projection with a rank-one spectator wire. -/
structure Rail (r : C → ℝ) (X Y : C) where
  batt : C
  f : Mor (X ⊗ₒ batt) (Y ⊗ₒ batt)
  one : r batt = 1

def Rung (k : ∀ n, Mor (X ⊗ₒ B n) (Y ⊗ₒ B n)) (n : ℕ) (p q : Rail r X Y) : Prop :=
  Steps p.f q.f (n+1) (B n) ∧ Steps p.f (k n) n q.batt

def Stairs (r : C → ℝ) : Prop :=
  ∀ {X Y : C} {B : ℕ → C}, (∀ n, r (B n) = toll n) → ∀ k,
  ∃ p : ℕ → Rail r X Y, ∀ n, Rung (B := B) k n (p n) (p (n+1))

lemma backwards {α : Type*} (R : ℕ → α → α → Prop)
    (h : ∀ n q, ∃ p, R n p q) (a : α) (m : ℕ) :
    ∃ p : ℕ → α, ∀ n < m, R n (p n) (p (n+1)) := by
  induction m generalizing R with
  | zero => exact ⟨fun _ => a, by simp⟩
  | succ m ih =>
    obtain ⟨p,hp⟩ := ih (fun n => R (n+1)) fun _ => h _
    obtain ⟨b,hb⟩ := h 0 (p 0)
    refine ⟨fun n => Nat.casesOn n b p, ?_⟩
    rintro (_|n) hn
    · exact hb
    · exact hp n (Nat.lt_of_succ_lt_succ hn)

theorem stairs_finite (hw : Weighting r) (hb : ∀ n, r (B n) = toll n)
    (k : ∀ n, Mor (X ⊗ₒ B n) (Y ⊗ₒ B n)) (m : ℕ) :
    ∃ p : ℕ → Rail r X Y, ∀ n < m, Rung k n (p n) (p (n+1)) := by
  refine backwards (Rung k) (fun n q => ?_) ⟨_,0,hw.unit⟩ m
  obtain ⟨g,hg⟩ := two_steps n q.f (k n)
  refine ⟨⟨_,g,?_⟩,hg⟩
  rw [hw.copies, Fintype.card_fin, Nat.cast_succ, hw.mul, q.one, one_mul, hb, toll_eq]

private lemma arch {c d b : ℝ} (hd : 0 ≤ d)
    (h : ∀ n : ℕ, n * ((c - d * toll n) * toll n) ≤ b) : c ≤ b := by
  by_contra! hb
  obtain ⟨n,hn⟩ := exists_nat_gt ((b+d) / (c-b))
  replace hn := (div_lt_iff₀ (sub_pos.mpr hb)).mp hn
  have hpos := mul_nonneg hd (toll_pos n).le
  -- (n+1)h: n*c - d + d*t ≤ n*b+b
  have ht : n * (c - d * toll n) ≤ ((n:ℝ) + 1) * b := by
    linear_combination ((n:ℝ) + 1) * h n - (n:ℝ) * (c - d * toll n) * toll_eq n
  apply lt_irrefl (0 : ℝ)
  linear_combination hn + ht + d * toll_eq n + hpos

theorem Stairs.projects (hs : Stairs r) (ha : Approx r) (X Y : C) :
    ∃ (W : C) (f : Mor (X ⊗ₒ W) (Y ⊗ₒ W)), r W = 1 ∧ Projects r f (r Y) 0 := by
  choose B k hb hk using (fun n => ha X Y _ _ (toll_pos n) (toll_pos n))
  obtain ⟨p,hp⟩ := hs hb k
  refine ⟨_,(p 0).f,(p 0).one, projects_iff_image.mpr ?_⟩
  intro Q T L h D η bal
  rw [(p 0).one, mul_one, mul_zero, sub_zero]
  let b := fun n => L (Q.map (p n).f (T.cyl _ D))
  have hm : Antitone b := by
    refine antitone_nat_of_succ_le fun n => ?_
    have hn : (↑(n+1 : ℕ) : ℝ) * (b (n+1) * r (B n)) ≤ b n :=
      (hp n).1.bound h D
    rwa [hb, mul_left_comm, Nat.cast_succ, toll_eq, mul_one] at hn
  refine arch h.scale_nonneg fun n => le_trans ?_ (hm (Nat.zero_le n))
  have hn := (hp n).2.bound h D
  rw [(p (n+1)).one, mul_one] at hn
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hn
  simpa only [hb] using (hk n).image h bal

end OAI.NumberTheory.Langlands.Transverse
