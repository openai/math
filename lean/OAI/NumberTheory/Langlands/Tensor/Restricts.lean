module

public import OAI.NumberTheory.Langlands.Tensor.Test.Product
public import OAI.NumberTheory.Langlands.Tensor.Law

/-!
# Restriction of tests

The relation is given by composing actions at a single site. Reordering
and zero padding are implicit since we work on tests.

We take a tariff and ask for contractions, so at the trivial tariff at
which all linear maps are contractions this is ordinary restriction.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K : Type} [Field K]

namespace Test

/-- `x` restricts to `y`, by sitewise contractions in tariff `τ`. -/
inductive Restricts (τ : Tariff K) : Test X K → Test X K → Prop
  | refl (x) : Restricts τ x x
  | trans {x y z} : Restricts τ x y → Restricts τ y z → Restricts τ x z
  | step {α β γ : Type} [Finite α] [Finite β] [Finite γ]
      (x : X) (C : Format X γ) (t : α × γ → K) (M : Matrix β α K) (h : τ.op M ≤ 0) :
      Restricts τ
        (Test.mk ((Format.single x).prod C) t)
        (Test.mk ((Format.single x).prod C) (act M t))

variable {τ : Tariff K} {x y z w : Test X K}

theorem Restricts.mul_right (h : Restricts τ x y) (z : Test X K) :
    Restricts τ (x * z) (y * z) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ ih ik => exact ih.trans ik
  | @step α β γ _ _ _ x C t M h =>
    induction z using Test.ind with
    | @h δ _ D u =>
      rw [mk_mul, mk_mul]
      let v : α × γ × δ → K := fun i => t (i.1, i.2.1) * u i.2.2
      have r := Restricts.step x (C.prod D) v M h
      have hin : Test.mk ((Format.single x).prod (C.prod D)) v =
          Test.mk (((Format.single x).prod C).prod D) (outer t u) :=
        mk_equiv (Equiv.prodAssoc ..).symm (fun _ _ _ => and_assoc) (fun _ => rfl)
      have hout : Test.mk ((Format.single x).prod (C.prod D)) (act M v) =
          Test.mk (((Format.single x).prod C).prod D) (outer (act M t) u) := by
        apply mk_equiv (Equiv.prodAssoc ..).symm (fun _ _ _ => and_assoc)
        rintro ⟨i,j,k⟩
        let := Fintype.ofFinite α
        simp [outer, act, v, finsum_eq_sum_of_fintype, Finset.sum_mul, mul_assoc]
      rwa [← hin, ← hout]

theorem Restricts.mul_left (h : Restricts τ x y) (z : Test X K) :
    Restricts τ (z * x) (z * y) := by
  rw [mul_comm, mul_comm z]
  exact h.mul_right z

theorem Restricts.mul (h : Restricts τ x y) (k : Restricts τ z w) :
    Restricts τ (x * z) (y * w) :=
  (h.mul_right z).trans (k.mul_left y)

end Test

theorem Price.MatrixLaw.of_restricts {p : Price X K} {τ} (hp : p.MatrixLaw τ)
    {x y} (h : Test.Restricts τ x y) : p y ≤ p x := by
  induction h with
  | refl => rfl
  | trans _ _ ih ik => exact ik.trans ih
  | step x C t M h => exact (hp.matrix x M C t).trans (add_le_of_nonpos_right h)

end OAI.NumberTheory.Langlands.Tensor
