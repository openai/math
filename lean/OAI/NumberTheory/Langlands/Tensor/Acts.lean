module

public import OAI.NumberTheory.Langlands.Tensor.Matrix

/-!
# Applying matrices in parallel

If maps cost at most `c i` each (in the sense of `Price.CostLE`), we can
apply them to a joint array for at most the sum of the costs. This uses
nothing of the laws, since `CostLE` is quantified over spectators.

We use the same argument here to build restrictions.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K : Type} [Field K]

/-- An abstract relation on tests with a cost. -/
structure TestRel (X K : Type) [Field K] where
  rel : Test X K → Test X K → WithBot ℝ → Prop
  refl : ∀ x, rel x x 0
  trans : ∀ {x y z a b}, rel x y a → rel y z b → rel x z (a+b)

def Price.rel (p : Price X K) : TestRel X K where
  rel x y c := p y ≤ p x + c
  refl _ := by rw [add_zero]
  trans h k := by rw [← add_assoc]; exact k.trans (add_le_add_left h _)

def Test.restrictionRel (τ : Tariff K) : TestRel X K where
  rel x y _ := Restricts τ x y
  refl := .refl
  trans := .trans

/-- Swap first two of a triple. -/
def swapFirst (α β γ : Type*) : α × β × γ ≃ β × α × γ where
  toFun t := (t.2.1,t.1,t.2.2)
  invFun t := (t.2.1,t.1,t.2.2)

namespace TestRel

variable {R : TestRel X K}
variable {α β γ δ : Type} [Finite α] [Finite β] [Finite γ] [Finite δ]
variable {A : Format X α} {B : Format X β} {C : Format X γ} {D : Format X δ}

def Acts (R : TestRel X K) (A : Format X α) (B : Format X β)
    (M : Matrix β α K) (a : WithBot ℝ) : Prop :=
  ∀ ⦃ρ⦄ [Finite ρ] (S : Format X ρ) (t),
    R.rel (Test.mk (A.prod S) t) (Test.mk (B.prod S) (act M t)) a

variable {M : Matrix β α K} {N : Matrix δ γ K} {a b : WithBot ℝ}

theorem Acts.eval (h : R.Acts A B M a) (t) :
    R.rel (Test.mk A t) (Test.mk B (onVec M t)) a := by
  have s := h .triv (fun p : α × Unit => t p.1)
  convert s using 1
  · symm
    exact Test.mk_equiv (Equiv.prodPUnit _) (fun _ _ _ => (and_iff_left trivial).symm)
      (fun _ => rfl)
  · symm
    exact Test.mk_equiv (Equiv.prodPUnit _) (fun _ _ _ => (and_iff_left trivial).symm)
      (fun _ => rfl)

theorem Acts.equiv (h : R.Acts C D N a)
    (e : α ≃ γ) (f : β ≃ δ)
    (eA : ∀ x i j, A.eqAt x i j ↔ C.eqAt x (e i) (e j))
    (eB : ∀ x i j, B.eqAt x i j ↔ D.eqAt x (f i) (f j))
    (m : ∀ i j, M i j = N (f i) (e j)) :
    R.Acts A B M a := by
  intro ρ _ S t
  convert h S (fun p => t (e.symm p.1,p.2)) using 1
  · exact Test.mk_equiv (e.prodCongr (.refl _))
      (fun _ _ _ => and_congr (eA ..).symm Iff.rfl)
      (fun i => congrArg (fun j => t (j,i.2)) (e.symm_apply_apply _))
  · apply Test.mk_equiv (f.prodCongr (.refl _))
      (fun _ _ _ => and_congr (eB ..).symm Iff.rfl)
    intro i
    change ∑ᶠ j, N (f i.1) j * t (e.symm j,i.2) = ∑ᶠ j, M i.1 j * t (j,i.2)
    let := Fintype.ofFinite α
    let := Fintype.ofFinite γ
    simp only [finsum_eq_sum_of_fintype]
    rw [← e.sum_comp]
    simp [m]

theorem Acts.outer (h : R.Acts A B M a) (k : R.Acts C D N b) :
    R.Acts (A.prod C) (B.prod D) (outerM M N) (a+b) := by
  intro ρ _ S t
  let u := fun p : α × γ × ρ => t ((p.1,p.2.1),p.2.2)
  have h₁ := h (C.prod S) u
  have k₁ := k (B.prod S) (fun p => act M u (p.2.1,p.1,p.2.2))
  have inp : Test.mk ((A.prod C).prod S) t = Test.mk (A.prod (C.prod S)) u :=
    Test.mk_equiv (Equiv.prodAssoc ..) (fun _ _ _ => and_assoc.symm) (fun _ => rfl)
  rw [inp]
  refine R.trans h₁ ?_
  convert k₁ using 1
  · exact Test.mk_equiv (swapFirst ..)
      (fun _ _ _ => and_left_comm) (fun _ => rfl)
  · apply Test.mk_equiv ((Equiv.prodAssoc ..).trans (swapFirst ..))
      (fun _ _ _ => and_left_comm.trans and_assoc.symm)
    rintro ⟨⟨i,j⟩,r⟩
    change ∑ᶠ y, N j y * ∑ᶠ x, M i x * t ((x,y),r) =
      ∑ᶠ p : α × γ, M i p.1 * N j p.2 * t (p,r)
    let := Fintype.ofFinite α
    let := Fintype.ofFinite γ
    simp only [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_left_comm ..

theorem Acts.pi {ι : Type} [Fintype ι] {α β : ι → Type}
    [∀ i, Finite (α i)] [∀ i, Finite (β i)]
    {A : ∀ i, Format X (α i)} {B : ∀ i, Format X (β i)}
    {M : ∀ i, Matrix (β i) (α i) K} {a : ι → WithBot ℝ}
    (h : ∀ i, R.Acts (A i) (B i) (M i) (a i)) :
    R.Acts (Format.pi A) (Format.pi B) (piM M) (∑ i, a i) := by
  revert ι
  apply Fintype.induction_empty_option
  · intro I J _ e ih α β _ _ A B M a h
    let := Fintype.ofEquiv J e.symm
    rw [← e.sum_comp a]
    apply (ih (M := fun i => M (e i)) (A := fun i => A (e i))
        (B := fun i => B (e i)) (a := fun i => a (e i)) (fun i => h (e i))).equiv
      (Equiv.piCongrLeft' α e.symm) (Equiv.piCongrLeft' β e.symm)
    · intro x j k
      simp only [Format.pi_eqAt]
      exact e.surjective.forall
    · intro x j k
      simp only [Format.pi_eqAt]
      exact e.surjective.forall
    · intro j k
      simp only [piM_apply, finprod_eq_prod_of_fintype]
      exact (e.prod_comp _).symm
  · intro α β _ _ A B M a h
    rw [Fintype.sum_empty]
    intro ρ _ S t
    have e : Test.mk ((Format.pi A).prod S) t =
        Test.mk ((Format.pi B).prod S) (act (piM M) t) := by
      apply Test.mk_equiv ((Equiv.ofUnique ..).prodCongr (.refl _))
      · simp
      · rintro ⟨i,r⟩
        let := Fintype.ofFinite (∀ i, α i)
        cases Subsingleton.elim i default
        simp [act, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
    rw [e]
    exact R.refl _
  · intro I _ ih α β _ _ A B M a h
    rw [Fintype.sum_option]
    have k := (h none).outer (ih (M := fun i => M (some i)) (A := fun i => A (some i))
      (B := fun i => B (some i)) (a := fun i => a (some i)) (fun i => h (some i)))
    apply k.equiv Equiv.piOptionEquivProd Equiv.piOptionEquivProd
    · intro x j l
      simp only [Format.pi_eqAt, Format.prod_eqAt]
      exact Option.forall
    · intro x j l
      simp only [Format.pi_eqAt, Format.prod_eqAt]
      exact Option.forall
    · intro j l
      simp only [piM_apply, finprod_eq_prod_of_fintype, outerM_apply]
      exact Fintype.prod_option (fun i => M i (j i) (l i))

end TestRel
end OAI.NumberTheory.Langlands.Tensor
