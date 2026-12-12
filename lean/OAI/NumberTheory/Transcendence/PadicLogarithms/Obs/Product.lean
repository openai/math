module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.Obs.Statement

/-!
# Chain as matrix product

A convenience lemma translating the chain notation (entry expansion)
to actual Mathlib matrix products.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Obs

variable {S X : Type} [Fintype S]

/-- Fold zero or more gates into the output map, last gate first. -/
def foldOut : {n : ℕ} → (Fin n → Matrix S S ℂ) → Matrix X S ℂ → Matrix X S ℂ
  | 0, _, r => r
  | n+1, a, r => foldOut (fun j : Fin n => a j.castSucc) (r * a (Fin.last n))

private lemma paths {n : ℕ} (a : Fin n → Matrix S S ℂ)
    (l : Matrix S X ℂ) (r : Matrix X S ℂ) (x y : X) :
    (foldOut a r * l) y x =
      ∑ s : Fin (n+1) → S, l (s 0) x * r y (s (Fin.last _)) *
        ∏ j : Fin n, a j (s j.succ) (s j.castSucc) := by
  induction n generalizing r with
  | zero =>
    rw [foldOut, Matrix.mul_apply]
    rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
    simp [mul_comm]
  | succ n ih =>
    rw [foldOut, ih]
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1+1) => S)).sum_comp,
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_last,
      Fin.snoc_castSucc, Fin.succ_castSucc]
    rw [Fin.succ_last, Fin.snoc_last, ← Fin.castSucc_zero (n := n+1), Fin.snoc_castSucc]
    ring

lemma chain_product {f : Format} (l : Matrix S f.End ℂ) (r : Matrix f.End S ℂ)
    (a : Fin f.n → Bit → Matrix S S ℂ) (x : f.Entry) :
    chain l r a x = (foldOut (fun j => a j (x.2.2 j)) r * l) x.2.1 x.1 :=
  (paths ..).symm

end OAI.NumberTheory.Transcendence.PadicLogarithms.Obs
