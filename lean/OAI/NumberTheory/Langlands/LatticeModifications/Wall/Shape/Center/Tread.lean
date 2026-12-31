module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cape

/-!
# Tensor criterion for a polynomial functional

Monomials are tensors; hence these special inputs determine any
rational-linear rule.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open MvPolynomial

variable {R : Roster} {S : Shape R} (c : S.Center)

lemma tensor_leg (i : c.profile.Leg) :
    c.tensor (if (c.profile.word.get i).down then -X i else X i) 0 =
      X ⟨c.i, .inl i⟩ := by
  cases h : (c.profile.word.get i).down <;> simp only [tensor,Bool.false_eq_true,↓reduceIte,map_neg,aeval_X,lining,h] <;> simp

open Classical in
lemma tensor_aux (i : c.profile.Aux) :
    c.tensor 1 (Pi.single i 1) = X ⟨c.i, .inr i⟩ := by
  rw [tensor,map_one,one_mul,Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ h
    rw [Pi.single_eq_of_ne h,pow_zero]

lemma tensor_mul (p e q d) : c.tensor p e * c.tensor q d = c.tensor (p*q) (e+d) := by
  simp only [tensor,map_mul,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
  exact mul_mul_mul_comm ..

lemma tensor_induction {P : MvPolynomial S.Panel ℚ → Prop}
    (tensor : ∀ p e, P (c.tensor p e))
    (add : ∀ f g, P f → P g → P (f+g)) (f) : P f := by
  suffices ∀ p e, P (f * c.tensor p e) by
    simpa [Center.tensor] using this 1 0
  induction f using MvPolynomial.induction_on with
  | C r =>
    intro p e
    have : c.tensor (C r) 0 = C r := by simp [Center.tensor]
    rw [← this,c.tensor_mul]
    exact tensor ..
  | add f g ih jh => intro p e; rw [add_mul]; exact add _ _ (ih ..) (jh ..)
  | mul_X f i ih =>
    intro p e
    rw [mul_assoc]
    obtain ⟨j,k⟩ := i
    have := c.eq j; subst j
    cases k with
    | inl i => rw [← c.tensor_leg i,c.tensor_mul]; exact ih ..
    | inr i => rw [← c.tensor_aux i,c.tensor_mul]; exact ih ..

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
