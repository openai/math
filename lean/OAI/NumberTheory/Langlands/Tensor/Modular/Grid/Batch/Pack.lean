module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Grid.Blocked

/-!
# Packing powers and gates along a batch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Modular.Grid

variable {K : Type} [Field K]

variable {n : ℕ} {X α β : Type}

namespace Batch

variable (p : Batch n)

theorem size_sum : ∑ j, p.size j = n := by
  simpa using Fintype.card_congr p.pack

theorem size_sum_real : ∑ j, (p.size j : ℝ) = n := by exact_mod_cast p.size_sum

theorem slice_pow (t : α → K) (a : Fin n → α) :
    tpow t n a = ∏ j, tpow t (p.size j) (p.slice a j) := by
  simp only [tpow, tpi, finprod_eq_prod_of_fintype]
  rw [← Equiv.prod_comp p.pack, Fintype.prod_sigma]
  rfl

def unpack : (Fin n → α) ≃ (∀ j, Fin (p.size j) → α) where
  toFun := p.slice
  invFun f i := (fun z : Σ j, Fin (p.size j) => f z.1 z.2) (p.pack.symm i)
  left_inv a := by ext; simp [slice]
  right_inv f := by
    ext
    exact congrArg (fun z : Σ j, Fin (p.size j) => f z.1 z.2) (p.pack.symm_apply_apply _)

variable {A : Format X α} {B : Format X β}
  (g : ∀ j, Gates (B.pow (p.size j)) (A.pow (p.size j)) K)

/-- Pack the local maps together. -/
def glue : Gates (B.pow n) (A.pow n) K where
  val x a b := ∏ j, g j x (p.slice a j) (p.slice b j)
  respects := by
    intro x a a' b b' ha hb
    rw [Format.pow_eqAt] at ha hb
    refine Finset.prod_congr rfl fun j _ => (g j).respects ?_ ?_
    · rw [Format.pow_eqAt]; exact fun _ => ha _
    · rw [Format.pow_eqAt]; exact fun _ => hb _

theorem glue_bound [CharZero K] {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ j, (g j).Bounded C) : (p.glue g).Bounded (C*n) := by
  intro x a b
  rw [← size_sum_real p, Finset.mul_sum]
  exact Bits.prod fun j _ => (h j _ _ _).mono
    (le_mul_of_one_le_right hc (by exact_mod_cast p.pos j))

theorem glue_apply [Finite X] [Finite β] (u : β → K) (a) :
    (p.glue g).apply (tpow u n) a =
    ∏ j, (g j).apply (tpow u (p.size j)) (p.slice a j) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite β
  simp only [Gates.apply, finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv p.unpack
  intro b
  rw [Finset.prod_mul_distrib, p.slice_pow u]
  simp only [Gates.coeff, finprod_eq_prod_of_fintype, glue]
  rw [Finset.prod_comm]
  rfl

end Batch
end OAI.NumberTheory.Langlands.Tensor.Modular.Grid
