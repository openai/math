module

public import OAI.NumberTheory.Langlands.RankStair
import Mathlib.Tactic.Linarith

/-!
# Tangent bins

Paper 8, `con:packet-tangent`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

/-- A finite band of bins listed from high to low. -/
structure Bins where
  n : ℕ
  start : ℝ
  mesh : ℝ
  pos : 0 < n
  mesh_pos : 0 < mesh

namespace Bins

instance : Inhabited Bins := ⟨1, 0, 1, Nat.one_pos, zero_lt_one⟩

variable (b : Bins)

/-- Score threshold at a bin edge. -/
def edge (j : Fin (b.n + 1)) : ℝ := b.start - j.val * b.mesh

theorem edge_zero : b.edge 0 = b.start := by simp [edge]

theorem step (i : Fin b.n) : b.edge i.castSucc = b.edge i.succ + b.mesh := by
  simp only [edge, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul]
  linarith

theorem sep {i j : Fin (b.n + 1)} (h : i < j) :
    b.edge j + b.mesh ≤ b.edge i := by
  have hv : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
  unfold edge
  linarith [mul_le_mul_of_nonneg_right hv b.mesh_pos.le]

theorem strictAnti : StrictAnti b.edge :=
  fun _ _ h => lt_of_lt_of_le (lt_add_of_pos_right _ b.mesh_pos) (b.sep h)

/-- Edges cover the interval of radius R. Upper endpoint strict, as we use
closed score cuts. -/
def Covers (R : ℝ) : Prop :=
  R < b.edge 0 ∧ b.edge (Fin.last b.n) ≤ -R

variable {L : Type*} [CompleteLattice L] (Y : Score L)

/-- Grading by edge cuts. When Y doesn't fit, outlying scores merge into outer layers. -/
def stair : RankStair b.n L where
  toFun j :=
    if j = 0 then ⊥ else if j = Fin.last b.n then ⊤ else Y.ge (b.edge j)
  monotone := by
    intro i j h
    dsimp only
    rcases eq_or_lt_of_le h with rfl | h
    · exact le_rfl
    have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt h)
    have hi : i ≠ Fin.last b.n := ne_of_lt (h.trans_le (Fin.le_last _))
    rw [ite_eq_right hi, ite_eq_right hj]
    split
    · exact bot_le
    split
    · exact le_top
    exact Y.ge_antitone (b.strictAnti h).le
  first := by simp
  last := by
    have : Fin.last b.n ≠ 0 := ne_of_gt (show 0 < Fin.last b.n from b.pos)
    rw [ite_eq_right this, ite_eq_left rfl]

/-- Y fits in the bins. -/
def Fits : Prop :=
  Y.ge (b.edge 0) = ⊥ ∧ Y.ge (b.edge (Fin.last b.n)) = ⊤

variable {b Y}

theorem Covers.fits {R : ℝ} (h : b.Covers R) (hy : Y.InRange (-R) R) : b.Fits Y := by
  constructor
  · apply bot_unique
    simpa only [Score.ge_constant, ite_eq_right h.1.not_ge] using hy.2 (b.edge 0)
  · apply top_unique
    simpa only [Score.ge_constant, ite_eq_left h.2] using hy.1 (b.edge (Fin.last _))

theorem Fits.stair_eq (h : b.Fits Y) (j : Fin (b.n + 1)) :
    b.stair Y j = Y.ge (b.edge j) := by
  simp only [stair]
  split
  · subst j; exact h.1.symm
  split
  · subst j; exact h.2.symm
  rfl

end Bins

end OAI.NumberTheory.Langlands.GaloisReciprocity
