module

public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Regalia
public import Mathlib.Algebra.Polynomial.Eval.Algebra

/-!
# Normal as polynomial in the order variable
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Regalia

open Polynomial

variable {ι : Type} (p q : Regalia ι)
  {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
  (x : ι → A)

def train : Polynomial A := p.normal (C ∘ x) X

lemma train_map (f : A →+* B) :
    (p.train x).map f = p.train (f ∘ x) := by
  change mapRingHom f (p.normal _ _) = p.normal _ _
  rw [p.map_normal]
  simp [Function.comp_def]

lemma train_eval (d : A) :
    (p.train x).eval d = p.normal x d := by
  change evalRingHom d (p.normal _ _) = _
  rw [p.map_normal]
  simp [Function.comp_def]

def bridge : Polynomial (MvPolynomial ι ℚ) :=
  p.train MvPolynomial.X - q.train MvPolynomial.X

lemma map_bridge :
    (p.bridge q).map (MvPolynomial.aeval (R:=ℚ) x).toRingHom = p.train x - q.train x := by
  rw [bridge,Polynomial.map_sub,train_map,train_map]
  simp [Function.comp_def]

variable {p q x}

lemma bridge_coeff (h : p.train x = q.train x) (j : ℕ) :
    MvPolynomial.aeval x ((p.bridge q).coeff j) = 0 := by
  change (MvPolynomial.aeval x).toRingHom _ = _
  rw [← coeff_map,map_bridge,h,sub_self,coeff_zero]

lemma bridge_sum (p q : Regalia ι) (x : ι → A) (d : A) :
    p.normal x d - q.normal x d = ∑ j ∈ (p.bridge q).support,
      MvPolynomial.aeval x ((p.bridge q).coeff j) * d ^ j := by
  rw [← train_eval, ← train_eval, ← Polynomial.eval_sub, ← map_bridge,
    eval_map, eval₂_eq_sum]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Regalia
