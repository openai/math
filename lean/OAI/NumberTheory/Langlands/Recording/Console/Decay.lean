module

public import OAI.NumberTheory.Langlands.Recording.Console.Split

/-! Local approximate Toeplitz arrays. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

namespace Decay

variable {C : Ac.{0}} {X I : C}

/-- Alternating word `(t d)^(2n+1) t`. -/
def word (d t : Mor X X) : ℕ → Mor X X
  | 0 => t ≫ₐ d ≫ₐ t
  | n+1 => t ≫ₐ d ≫ₐ t ≫ₐ d ≫ₐ word d t n

private def col (u : Mor X I) (s : Mor I I) : ℕ → Mor X I
  | 0 => u
  | n+1 => col u s n ≫ₐ s ≫ₐ s

private def row (v : Mor I X) (j : Mor I I) : ℕ → Mor I X
  | 0 => v
  | n+1 => j ≫ₐ j ≫ₐ row v j n

private theorem first (t : Mor X X) (p : Mor X I) (i : Mor I X) (n : ℕ) :
    (t ≫ₐ p) ≫ₐ row (i ≫ₐ t) (i ≫ₐ t ≫ₐ p) n = word (p ≫ₐ i) t n := by
  induction n with
  | zero => simp [row,word]
  | succ n ih =>
    rw [row,word, ← ih]
    simp

variable [Abel C] [Measured C]

private theorem shift {s j : Mor I I} {e : ℝ} (h : dist (s ≫ₐ j) (aid _) ≤ e)
    (u : Mor X I) (v : Mor I X) (c r n : ℕ) :
    dist (col u s (c+n) ≫ₐ row v j (r+n)) (col u s c ≫ₐ row v j r) ≤ n * (2*e) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, ← add_assoc,col,row,Nat.cast_succ,add_comm (n : ℝ),add_mul,one_mul]
    refine (dist_triangle ..).trans (add_le_add ?_ ih)
    rw [Mor.seq_assoc]
    refine (Mor.dist_seq_right ..).trans ?_
    rw [← Mor.seq_assoc, ← Mor.seq_assoc]
    -- dist postcomposition
    have k : dist ((s ≫ₐ s) ≫ₐ j ≫ₐ j) (aid _) ≤ 2*e := by
      rw [two_mul]
      refine (dist_triangle _ (s ≫ₐ j) _).trans (add_le_add ?_ h)
      rw [Mor.seq_assoc]
      refine (Mor.dist_seq_right ..).trans ?_
      simpa using (Mor.dist_seq_left (s ≫ₐ j) (aid _) j).trans h
    simpa using (Mor.dist_seq_left ((s ≫ₐ s) ≫ₐ j ≫ₐ j) (aid _) (row v j (r+n))).trans k

structure Net (d t : Mor X X) (e : ℝ) where
  mid : C
  small : len C mid ≤ len C X
  col : ℕ → Mor X mid
  row : ℕ → Mor mid X
  y : Mor X X
  solves : d ≫ₐ y ≫ₐ d = d
  diagonal (c : ℕ) : dist (col c ≫ₐ row c) y ≤ (c+1 : ℝ) * (2*e)
  lower (c r : ℕ) (h : c < r) :
    dist (col c ≫ₐ row r) (word d t (r-(c+1))) ≤ (c+1 : ℝ) * (2*e)

variable [Tensor C] [Flex C]

private theorem factored {p : Mor X I} {i : Mor I X} (hp : p.Epic) (hi : i.Monic)
    (t : Mor X X) {e : ℝ} (h : len C I - (len C).rk (i ≫ₐ t ≫ₐ p) ≤ e) :
    Nonempty (Net (p ≫ₐ i) t e) := by
  let j := i ≫ₐ t ≫ₐ p
  let u := t ≫ₐ p
  let v := i ≫ₐ t
  obtain ⟨s,b,a⟩ := pseudo j
  obtain ⟨y,f,k⟩ := solve hi hp (aid _) (col u s 1 ≫ₐ row v j 0)
  have l : dist ((j ≫ₐ s) ≫ₐ s ≫ₐ j) (aid _ ≫ₐ aid _) ≤ 2*e := by
    rw [two_mul]
    exact (Mor.dist_seq ..).trans (add_le_add (a.trans h) (b.trans h))
  have g : dist (col u s 1 ≫ₐ row v j 0) y ≤ 2*e := by
    refine k.trans ?_
    simpa [j,col,row,u,v] using l
  refine ⟨⟨I,?_,fun c => col u s (1+c),row v j,y,?_,?_,?_⟩⟩
  · rw [← (len C).rk_epic hp]
    exact (len C).rk_le_src p
  · calc
      _ = p ≫ₐ (i ≫ₐ y ≫ₐ p) ≫ₐ i := by simp
      _ = _ := by rw [f,Mor.aid_seq]
  · intro c
    rw [add_mul,one_mul]
    refine (dist_triangle ..).trans (add_le_add ?_ g)
    simpa only [zero_add] using shift (b.trans h) u v 1 0 c
  · intro c r hc
    rw [← first t p i, add_comm 1 c]
    have m := shift (b.trans h) u v 0 (r-(c+1)) (c+1)
    rw [zero_add,Nat.sub_add_cancel hc, Nat.cast_add,Nat.cast_one] at m
    exact m

theorem net (d t : Mor X X) {e : ℝ}
    (h : (len C).rk d - (len C).rk (d ≫ₐ t ≫ₐ d) ≤ e) : Nonempty (Net d t e) := by
  rw [← d.factor_incl]
  refine factored d.factor_epic d.range.incl_monic t ?_
  suffices (len C).rk (d.range.incl ≫ₐ t ≫ₐ d.factor) =
      (len C).rk (d ≫ₐ t ≫ₐ d) by rw [this]; exact h
  rw [← (len C).rk_seq_monic _ d.range.incl_monic,
      ← (len C).rk_epic_seq d.factor_epic]
  simp only [Mor.seq_assoc,Mor.factor_incl]
  rw [← Mor.seq_assoc,d.factor_incl]

end Decay

end OAI.NumberTheory.Langlands.Recording.Console
