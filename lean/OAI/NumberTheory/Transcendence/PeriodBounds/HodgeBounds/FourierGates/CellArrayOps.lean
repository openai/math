module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.CellArray
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArrayCertificateOps
import OAI.NumberTheory.Transcendence.Schanuel.Winding.Bounded

/-!
# Two-level Fourier arrays at cell level: lemmas
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation Batch ShiftedLattice Circuit Window Matrix
open scoped Kronecker

variable {ι : Type} {W : Env ι} [Sound] [HasCellAction]
variable {n : ι → ℕ} [∀ i, NeZero (n i)] {d : ℕ} [NeZero d]
variable {X : ThermalReg W.thermalScale}

variable (y : Cell W (rackP n ◇ X))

lemma unturn_turn : unturn (turn y) = y := run_inv ..
lemma turn_unturn : turn (unturn y) = y := run_inv' ..

lemma turn_pushes :
    Pushes y (turn y) (fun i => dft (n i) ⊗ₖ 1) := y.pushes_run _

lemma unturn_pushes :
    Pushes y (unturn y) (fun i => (dft (n i))ᴴ ⊗ₖ (1 : Matrix (X i) (X i) ℂ)) := y.pushes_run _

lemma turn_repeat (x : Cell W X) : turn (copies (rack n) x) = copies (rack n) x :=
  run_dft_repeat ..

lemma unturn_repeat (x : Cell W X) : unturn (copies (rack n) x) = copies (rack n) x := by
  rw [← turn_repeat, unturn_turn, turn_repeat]

variable {ok : Cell W (ringP d ◇ X) → Prop}
  {f f' : Index (rack n) → Index (ringReg ι d) → Cell W X}
  {y y' : Cell W (rackP n ◇ ringP d ◇ X)}

lemma fan_const (x : Cell W X) (h : ok (copies (ringReg ι d) x)) :
    Fan ok (fun _ _ => x) (copies (rack n) (copies (ringReg ι d) x)) := by
  refine ⟨_, fun _ => ⟨spool_const .., h⟩, ?_⟩
  rw [unturn_repeat]
  exact spool_const ..

/- Mirrors the one-level calculus in OAI.NumberTheory.Transcendence.Schanuel.Winding.Basis. -/
lemma Fan.sup (h : Fan ok f y) (k : Fan ok f' y') (ho : ∀ a b, ok a → ok b → ok (a ⊔ b)) :
    Fan ok (fun l r => f l r ⊔ f' l r) (y ⊔ y') := by
  obtain ⟨_, g, h⟩ := h
  obtain ⟨_, g', k⟩ := k
  refine ⟨_, fun l => ⟨(g l).1.sup (g' l).1, ho _ _ (g l).2 (g' l).2⟩, ?_⟩
  rw [unturn, LatticeAction.run_sup]; exact h.sup k

lemma Fan.inf (h : Fan ok f y) (k : Fan ok f' y') (ho : ∀ a b, ok a → ok b → ok (a ⊓ b)) :
    Fan ok (fun l r => f l r ⊓ f' l r) (y ⊓ y') := by
  obtain ⟨_, g, h⟩ := h
  obtain ⟨_, g', k⟩ := k
  refine ⟨_, fun l => ⟨(g l).1.inf (g' l).1, ho _ _ (g l).2 (g' l).2⟩, ?_⟩
  rw [unturn, LatticeAction.run_inf]; exact h.inf k

lemma Fan.shift (h : Fan ok f y) (s : ℝ) (ho : ∀ a, ok a → ok (shift a s)) :
    Fan ok (fun l r => shift (f l r) s) (shift y s) := by
  obtain ⟨_, g, h⟩ := h
  refine ⟨_, fun l => ⟨(g l).1.shift s, ho _ (g l).2⟩, ?_⟩
  rw [unturn, LatticeAction.run_shift]; exact h.shift _

lemma Fan.unique (h : Fan ok f y) (k : Fan ok f y')
    (hn : Cheap W.toPace (rack n)) (hd : Cheap W.toPace (ringReg ι d)) : y = y' := by
  obtain ⟨a,g,h⟩ := h
  obtain ⟨b,g',k⟩ := k
  have ab : a = b := funext fun l => (g l).1.table.unique (g' l).1.table hd
  subst b
  rw [← turn_unturn y, h.table.unique k.table hn, turn_unturn]

/-- Acting by conjugated columns. -/
lemma Fan.pushes (h : Fan ok f y)
    (M : ∀ i, Fin (n i) → Fin d → Matrix (X i) (X i) ℂ)
    {b : ℝ} (mf : ∀ (l : Index (rack n)) (r : Index (ringReg ι d)),
      BoundedSurj W.thermalScale X X (fun i => M i (l i) (r i)) b)
    (col : ∀ l r, Pushes (f l r) (f' l r) (fun i => M i (l i) (r i)))
    (all : Pushes y y' (fun i => Pump.prism (M i)))
    (ho : ∀ a a' m, BoundedSurj W.thermalScale ((ringReg ι d).prod X) ((ringReg ι d).prod X) m b →
      Pushes a a' m → ok a → ok a') :
    Fan ok f' y' := by
  obtain ⟨g, hg, h⟩ := h
  let R (i) (j) := OAI.Analysis.MatrixNorm.rowBlockDiagonal (M i j)
  have rf (l : Index (rack n)) :
      BoundedSurj W.thermalScale ((ringReg ι d).prod X) ((ringReg ι d).prod X) (fun i => R i (l i)) b :=
    Winding.boundedSurj_block (mf l)
  choose g' hr using fun l => (rf l).exists_push (Y := ringP d ◇ X) (g l)
  refine ⟨g', fun l => ⟨?_, ho _ _ _ (rf l) (hr l) (hg l).2⟩, h.pushes R hr ?_⟩
  · exact (hg l).1.pushes (fun i => M i (l i)) (col l) (hr l)
  have yf := turn_pushes (unturn y)
  rw [turn_unturn] at yf
  refine ((yf.trans all).trans (unturn_pushes _)).congr fun i => ?_
  rw [Pump.prism]
  let F := dft (n i) ⊗ₖ (1 : Matrix (Fin d × X i) (Fin d × X i) ℂ)
  let G := (dft (n i))ᴴ ⊗ₖ (1 : Matrix (Fin d × X i) (Fin d × X i) ℂ)
  have gf : G * F = 1 := by
    rw [show G * F = _ from (mul_kronecker_mul ..).symm, dft_conjTranspose_mul,
      Matrix.one_mul, one_kronecker_one]
  change G * (F * OAI.Analysis.MatrixNorm.rowBlockDiagonal (R i) * G * F) = OAI.Analysis.MatrixNorm.rowBlockDiagonal (R i)
  rw [Matrix.mul_assoc (F * _), gf, Matrix.mul_one, ← Matrix.mul_assoc, gf, Matrix.one_mul]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
