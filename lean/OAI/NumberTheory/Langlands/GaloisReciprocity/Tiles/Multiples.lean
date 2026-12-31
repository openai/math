module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.FlagGhost
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# Standard natural multiples in ink
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Logic.Langlands.Pulse UFrame

variable [Scope] [Clock]

lemma ink_nat_mul (n : ℕ) (x : ∀ [Tick], ℝ) :
    ink (n*x) = n * ink x := by
  rw [ink_std_mul, std_natCast]

variable {L : ∀ [Tick], Type*} [∀ [Tick], CompleteLattice L]
  [∀ [Tick], Ranked L] [∀ [Tick], CutOK L]
  (x y : ∀ [Tick], Score2 L)

lemma dot_nat_left (n : ℕ) : dot (x.scale n) y = n * dot x y := by
  rw [dot_scale_std _ _ (Nat.cast_nonneg _), std_natCast]

lemma dot_nat_right (n : ℕ) : dot x (y.scale n) = n * dot x y := by
  rw [dot_comm,dot_nat_left,dot_comm]

variable {x y} {u v : ∀ [Tick], Score2 L}

lemma Tame.multiple (h : Tame x) (n : ℕ) : Tame (x.scale n) :=
  h.scale (by pulse; positivity) (limited_std n).moderate

lemma Opp.multiple (h : Opp x y) (n : ℕ) : Opp (x.scale n) (y.scale n) := by
  rw [opp_iff]
  refine ⟨h.one.multiple _, h.two.multiple _, ?_⟩
  simp only [dot_nat_left,dot_nat_right]
  linear_combination (n : HR)^2 * (opp_iff.mp h).2.2

lemma Along.multiple (h : Along u v x) (n : ℕ) : Along u v (x.scale n) := by
  refine ⟨h.opp,h.tame.multiple _,?_⟩
  rw [dot_nat_left,dot_nat_left,←mul_add,h.sat,mul_zero]

lemma Along.axis_multiple (h : Along u v x) (n : ℕ) :
    Along (u.scale n) (v.scale n) x := by
  refine ⟨h.opp.multiple _,h.tame,?_⟩
  rw [dot_nat_right,dot_nat_right,←mul_add,h.sat,mul_zero]

lemma Along.shift_multiple (h : Along u v x) (n : ℕ) :
    Along u v (x + u.scale n) :=
  h.plus (h.opp.along_self.multiple n)

lemma Along.dot_shift (h : Along u v x) (g : Along u v y) (n : ℕ) :
    dot (x + u.scale n) y = dot x y + n * dot y u := by
  rw [(h.axis_multiple n).translate (g.axis_multiple n), dot_nat_left, dot_comm u]

lemma Along.dot_shifts (h : Along u v x) (g : Along u v y) (n m : ℕ) :
    dot (x + u.scale n) (y + u.scale m) =
      dot x y + m * dot x u + n * dot y u + n * m * dot u u := by
  rw [h.dot_shift (g.shift_multiple m), dot_comm x, g.dot_shift h,
    g.dot_shift h.opp.along_self, dot_comm y x]
  ring

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
