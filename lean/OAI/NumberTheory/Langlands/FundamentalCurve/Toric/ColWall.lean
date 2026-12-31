module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.WallTensor

/-!
# Repeated walls
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

/-- Repeated horizontal axis. -/
abbrev canvas (A : R.Bundle) (d : ℕ) := colB fun _ : Fin d => A

lemma canvas_rank (A : R.Bundle) (d) :
    (canvas A d).rank = A.rank^d := by
  induction d with
  | zero => rw [pow_zero]; exact R.rank_unit
  | succ d ih =>
    rw [pow_succ', ← ih]
    exact R.rank_tensor ..

lemma canvas_alive [NeutralTensor R] {A : R.Bundle} (h : Alive A) (d) :
    Alive (canvas A d) where
  neutral := by
    induction d with
    | zero => exact NeutralTensor.unit
    | succ d ih => exact h.neutral.tensor ih
  pos := by rw [canvas_rank]; exact pow_pos h.pos _

variable {A : R.Bundle} {v : R.Place}

namespace Wall
variable (w : Wall v A)

@[implicit_reducible] def canvasWall : ∀ d, Wall v (canvas A d)
  | 0 => .plain v R.unit
  | d+1 => w.tensor (canvasWall d)

def block : ∀ {d}, (w.canvasWall d).Block → Fin d → w.Block
  | 0, _ => Fin.elim0
  | _+1, r => Fin.cons r.1 (block r.2)

lemma canvas_mass (d) : (w.canvasWall d).mass = w.mass^d := by
  induction d with
  | zero =>
    change (plain v R.unit).mass = _
    rw [pow_zero, mass_plain]
    exact R.rank_unit
  | succ d ih =>
    rw [pow_succ', ← ih]
    exact mass_tensor ..

end Wall

lemma canvas_loads [Compatible R] {ι : Type} {p : ι → R.Place}
    (w : ∀ i, Wall (p i) A)
    {d : ℕ} (x : Fin d → A.Cut) (c : Fin d → ℝ)
    (h : Fin d → ∀ i, (w i).Block → Prop)
    (l : ∀ j, Loads w (h j) (x j) (c j)) :
    Loads (fun i => (w i).canvasWall d)
      (fun i r => ∀ j, h j i ((w i).block r j))
      (colBox x) (∑ j, c j) := by
  induction d with
  | zero =>
    simp only [IsEmpty.forall_iff, Finset.univ_eq_empty, Finset.sum_empty]
    exact Loads.plain p NeutralTensor.unit
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    simp only [Wall.block, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    exact (l 0).tensor (ih (Fin.tail x) (Fin.tail c) (Fin.tail h) fun _ => l _)
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
