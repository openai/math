module

public import OAI.NumberTheory.Langlands.Tensor.Acts

/-! # Calculus for matrix costs -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K : Type} [Field K] {p : Price X K} {τ : Tariff K}

section

variable {α β γ δ : Type} [Finite α] [Finite β] [Finite γ] [Finite δ]

namespace Price.CostLE

variable {A : Format X α} {B : Format X β} {C : Format X γ} {D : Format X δ}
  {M : Matrix β α K} {N : Matrix δ γ K} {a b : WithBot ℝ}

theorem acts (h : p.CostLE A B M a) : p.rel.Acts A B M a := h

theorem mono (h : p.CostLE A B M a) (hab : a ≤ b) : p.CostLE A B M b :=
  fun _ _ S t => (h S t).trans (add_le_add_right hab _)

theorem eval (h : p.CostLE A B M a) (t) :
    p.eval B (onVec M t) ≤ p.eval A t + a :=
  h.acts.eval t

theorem equiv (h : p.CostLE C D N a)
    (e : α ≃ γ) (f : β ≃ δ)
    (eA : ∀ x i j, A.eqAt x i j ↔ C.eqAt x (e i) (e j))
    (eB : ∀ x i j, B.eqAt x i j ↔ D.eqAt x (f i) (f j))
    (m : ∀ i j, M i j = N (f i) (e j)) :
    p.CostLE A B M a :=
  h.acts.equiv e f eA eB m

theorem outer (h : p.CostLE A B M a) (k : p.CostLE C D N b) :
    p.CostLE (A.prod C) (B.prod D) (outerM M N) (a+b) :=
  h.acts.outer k.acts

theorem one [DecidableEq α] : p.CostLE A A 1 0 := by
  intro _ _ S t
  rw [act_one, add_zero]

theorem mul {ρ : Type} [Fintype ρ] {B : Format X ρ}
    {N : Matrix γ ρ K} {M : Matrix ρ α K}
    (k : p.CostLE B C N b) (h : p.CostLE A B M a) :
    p.CostLE A C (N*M) (a+b) := by
  intro _ _ S t
  rw [act_mul, ← add_assoc]
  exact (k S _).trans (add_le_add_left (h S t) _)

end Price.CostLE

theorem vectorPrice_cost (τ : Tariff K) (A : Format X α) (B : Format X β)
    (M : Matrix β α K) (a) :
    (vectorPrice τ).CostLE A B M a ↔ τ.op M ≤ a := by
  constructor
  · intro h
    apply τ.op_le_iff.mpr
    intro t
    have := h.eval t
    rwa [vectorPrice_eval, vectorPrice_eval, add_comm] at this
  · intro h _ _ S t
    rw [vectorPrice_eval, vectorPrice_eval, add_comm]
    exact (τ.vec_act ..).trans (add_le_add_left h _)

theorem Tariff.op_outer (τ : Tariff K) (M : Matrix β α K) (N : Matrix δ γ K) :
    τ.op (outerM M N) ≤ τ.op M + τ.op N := by
  have h := vectorPrice_matrixLaw (X := Unit) τ
  exact (vectorPrice_cost ..).mp ((h.matrix () M).outer (h.matrix () N))

end

variable {ι : Type} {α β : ι → Type} [∀ i, Finite (α i)] [∀ i, Finite (β i)]

section

variable [Fintype ι]

theorem Price.CostLE.pi
    {A : ∀ i, Format X (α i)} {B : ∀ i, Format X (β i)}
    {M : ∀ i, Matrix (β i) (α i) K} {a : ι → WithBot ℝ}
    (h : ∀ i, p.CostLE (A i) (B i) (M i) (a i)) :
    p.CostLE (Format.pi A) (Format.pi B) (piM M) (∑ i, a i) :=
  TestRel.Acts.pi (fun i => (h i).acts)

theorem Price.MatrixLaw.legs (h : p.MatrixLaw τ) (x : ι → X)
    (M : ∀ i, Matrix (β i) (α i) K) :
    p.CostLE (.legs x) (.legs x) (piM M) (∑ i, τ.op (M i)) :=
  .pi (fun i => h.matrix (x i) (M i))

theorem Price.MatrixLaw.legMap (h : p.MatrixLaw τ) (x : ι → X)
    (M : ∀ i, Matrix (β i) (α i) K) (t) :
    p.eval (.legs x) (legMap M t) ≤ p.eval (.legs x) t + ∑ i, τ.op (M i) :=
  (h.legs x M).eval t

theorem Tariff.op_pi (τ : Tariff K) (M : ∀ i, Matrix (β i) (α i) K) :
    τ.op (piM M) ≤ ∑ i, τ.op (M i) :=
  (vectorPrice_cost ..).mp ((vectorPrice_matrixLaw τ).legs id M)

end

variable [Finite ι]

theorem Test.Restricts.legMap (x : ι → X) (M : ∀ i, Matrix (β i) (α i) K)
    (h : ∀ i, τ.op (M i) ≤ 0) (t) :
    Test.Restricts τ (Test.mk (.legs x) t) (Test.mk (.legs x) (legMap M t)) := by
  let := Fintype.ofFinite ι
  have k (i) : (Test.restrictionRel τ).Acts (.single (x i)) (.single (x i)) (M i) 0 := by
    intro _ _ C t
    exact Test.Restricts.step _ C t _ (h i)
  exact (TestRel.Acts.pi k).eval t

end OAI.NumberTheory.Langlands.Tensor
