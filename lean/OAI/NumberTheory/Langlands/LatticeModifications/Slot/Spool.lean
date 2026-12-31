module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Stitch
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Codes on one spool
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open ArithmeticShtukas


open scoped Ac

variable {N : Ac} [Tensor N] {S : WireSys N} {X Y W : N}

open Finset

structure Spool (x : S.pred X) (r : ℕ → S.pred X) (ε : ℝ) where
  W : N
  n : ℕ
  n_pos : 0 < n
  m : ℝ
  m_pos : 0 < m
  k : ℕ → S.pred W
  k_top : k 0 = ⊤
  k_anti : Antitone k
  k_bot : k n = ⊥
  k_step (i) : i < n → rk (k i) - rk (k (i+1)) = m
  a : ℕ → S.pred W
  a_mass (i) : i < n → rk (⊤ : S.pred W) - rk (a i) = m
  a_inf : (range n).inf a = ⊥
  u : S.pred (X ⊗ₒ W)
  tall : n * m * (rk x - ε) ≤ rk u
  near (i) : i < n →
    gap (strip (k (i+1)) (k i) u) (stitch (k (i+1)) (k i) x) ≤ m * ε
  far (i) : i < n → gap u (stitch (a i) ⊤ (r i)) ≤ m * ε

theorem Spool.weave [S.Independent] {x : S.pred (X ⊗ₒ Y)} {r} {ε : ℝ}
    (s : Spool x r ε) (he : 0 ≤ ε)
    (hr : ∀ i, rk (r i) = rk x)
    (h : ∀ i, ∃ y, Swatch y ∧ dist y (r i) ≤ ε) :
    Coverlet x (11*ε) := by
  choose y hy dy using h
  let k i := S.ten.lcyl (X ⊗ₒ Y) (s.k i)
  let g i := stitch (s.k (i+1)) (s.k i) x
  let p i := stitch (s.a i) ⊤ (r i)
  let q i := stitch (s.a i) ⊤ (y i)
  have pa : rk ((range s.n).inf p) ≤ s.n * (rk x * s.m) := by
    refine (rk_stitched _ _ s.a_inf r).trans ?_
    rw [← nsmul_eq_mul, ← card_range s.n, ← sum_const, card_range]
    apply sum_le_sum
    intro i hi
    rw [hr, s.a_mass i (mem_range.mp hi)]
  have ga : ∑ i ∈ range s.n, (rk (g i) - rk (k (i+1))) = s.n * (rk x * s.m) := by
    rw [← nsmul_eq_mul, ← card_range s.n, ← sum_const, card_range]
    apply sum_congr rfl
    intro i hi
    change rk (stitch _ _ _) - rk (S.ten.lcyl _ _) = _
    rw [rk_stitch (s.k_anti (Nat.le_succ i)), s.k_step i (mem_range.mp hi)]
  have ka : rk (k s.n) = 0 := by unfold k; rw [s.k_bot, S.ten.lcyl_bot, RankPP.rk_bot]
  have le : s.m * ε ≤ s.m * ε * 2 := by linarith [mul_nonneg s.m_pos.le he]
  have approx (i : ℕ) (hi : i < s.n) : rdist (q i) (p i) ≤ ε * s.m := by
    refine (dist_stitch le_top ..).trans ?_
    rw [s.a_mass i hi]
    exact mul_le_mul_of_nonneg_right (dy i) s.m_pos.le
  have anti : Antitone k := fun _ _ h => S.ten.lcyl_mono _ (s.k_anti h)
  have kt : k 0 = ⊤ := by unfold k; rw [s.k_top, S.ten.lcyl_top]
  obtain ⟨i, hi, hi'⟩ := Slot.decode (u := s.u) (g := g) s.n_pos anti kt
    (fun i hi => (s.far i hi).trans le) (fun i hi => (s.near i hi).trans le) approx
    ((add_le_add_left (add_le_add_left pa _) _).trans (by rw [ga, ka]; linarith only [s.tall]))
  refine ⟨s.W, s.k (i+1), s.k i, s.k_anti (Nat.le_succ i),
    sub_pos.mp (by rw [s.k_step i hi]; exact s.m_pos), _,
    (Patch.inf_finset (p := q) (fun j => (hy j).stitch ..) (range s.n)).strip
      (s.k (i+1)) (s.k i), ?_⟩
  rw [dist_eq_rdist, s.k_step i hi]
  exact hi'.trans (by apply le_of_eq; ring)

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
