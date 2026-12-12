module

public import OAI.NumberTheory.Transcendence.Eff.MatrixSA
public import OAI.NumberTheory.Transcendence.Groups.RSys.Block

/-! # Semialgebraic GL tensor calculus -/

public section

namespace OAI.NumberTheory.Transcendence.Geo.SA

open Matrix Groups

variable {k : Set ℝ} {X R : Type*} [SACoord X] [CommRing R] [SACoord R]
variable {m n : Type*} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

@[sadef] protected lemma glDual {f : X → GL n R} (hf : SA k f) :
    SA k (fun x ↦ glDual (f x)) :=
  units_iff.mpr ⟨hf.units_inv.matrix_transpose, hf.units_val.matrix_transpose⟩

@[sadef] protected lemma glReindex {f : X → GL m R} (hf : SA k f) (e : m ≃ n) :
    SA k (fun x ↦ glReindex e (f x)) :=
  units_iff.mpr ⟨hf.units_val.matrix_reindex .., hf.units_inv.matrix_reindex ..⟩

@[sadef] protected lemma glSum [SAAdd k R] {f : X → GL m R × GL n R} (hf : SA k f) :
    SA k (fun x ↦ glSum (f x)) :=
  units_iff.mpr
    ⟨hf.fst.units_val.matrix_fromBlocks zero zero hf.snd.units_val,
      hf.fst.units_inv.matrix_fromBlocks zero zero hf.snd.units_inv⟩

@[sadef] protected lemma glTens [SAMul k R] {f : X → GL m R × GL n R} (hf : SA k f) :
    SA k (fun x ↦ glTens (f x)) :=
  units_iff.mpr
    ⟨hf.fst.units_val.matrix_kronecker hf.snd.units_val,
      hf.fst.units_inv.matrix_kronecker hf.snd.units_inv⟩

@[sadef] protected lemma glBlock [SAAdd k R] {d : m → Type*}
    [∀ i, DecidableEq (d i)] [∀ i, Fintype (d i)] {f : X → ∀ i, GL (d i) R}
    (hf : SA k f) : SA k (fun x ↦ glBlock (f x)) :=
  units_iff.mpr
    ⟨matrix_blockDiagonal' (pi fun i ↦ (hf.app i).units_val),
      matrix_blockDiagonal' (pi fun i ↦ (hf.app i).units_inv)⟩

variable [SAAdd k R] [SAMul k R]

@[sadef] protected lemma glCopies {f : X → GL n R} (hf : SA k f) :
    SA k (fun x ↦ glCopies m (f x)) :=
  (one.prod_mk hf).glTens

@[sadef] lemma tensor_eval {n : Type} [DecidableEq n] [Fintype n]
    {f : X → GL n R} (hf : SA k f) (e : TensorExpr) :
    SA k (fun x ↦ e.eval (f x)) := by
  induction e with
  | x => exact hf
  | one => exact one
  | plus _ _ ih jh => exact (ih.prod_mk jh).glSum
  | tens _ _ ih jh => exact (ih.prod_mk jh).glTens
  | dual _ ih => exact ih.glDual

end OAI.NumberTheory.Transcendence.Geo.SA
