module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Star
public import OAI.NumberTheory.Langlands.LatticeModifications.EarnAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Pattern

/-!
# Marked cost by normal recurrence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

variable {R : Roster} {S : Shape R}

open AG Space Rialto Moment MvPolynomial
open scoped TensorProduct

variable (c : S.Center) (z : c.Quill)
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

section
variable {ι : Type} {K : Type*} [CommRing K] [Algebra ℚ K]
  (x : ι → K) (spot : K →ₗ[ℚ] ℚ)

/-- Integrate real panel coefficients using the rational functional. -/
def income : Leaf ι →ₗ[ℝ] ℝ :=
  let sub : Leaf ι →ₐ[ℝ] ℝ ⊗[ℚ] K :=
    aeval (Algebra.TensorProduct.includeRight ∘ x)
  let op : K →ₗ[ℚ] ℝ := (Algebra.linearMap ℚ ℝ).comp spot
  (op.liftBaseChange ℝ).comp sub.toLinearMap

private lemma sub_rat (q : MvPolynomial ι ℚ) :
    aeval (R := ℝ) (Algebra.TensorProduct.includeRight (A := ℝ) ∘ x) (aeval X q) =
      1 ⊗ₜ[ℚ] aeval x q := by
  let inc : K →ₐ[ℚ] ℝ ⊗[ℚ] K := Algebra.TensorProduct.includeRight
  have h : ((aeval (R := ℝ) (inc ∘ x)).restrictScalars ℚ).comp (aeval X) =
      inc.comp (aeval x) := by ext; simp
  exact DFunLike.congr_fun h q

lemma income_rat (q : MvPolynomial ι ℚ) :
    income x spot (aeval X q) = spot (aeval x q) := by
  simp [income, sub_rat]

lemma income_zero {q : MvPolynomial ι ℚ} (h : aeval x q = 0) (y : Leaf ι) :
    income x spot (y * aeval X q) = 0 := by
  simp [income, sub_rat, h]

end

variable [Good (pt R.k)]

/-- Integration of the real panel polynomial on the marker. -/
def proceeds : Leaf S.Panel →ₗ[ℝ] ℝ :=
  income ((c.trim z).highC c.idx) (spot.comp (flatOp (toPt (c.trim z).C)).integral)

lemma proceeds_card (p : MvPolynomial S.Panel ℚ) :
    c.proceeds z (aeval X p) = c.card z p := by
  rw [proceeds,income_rat]
  have e : aeval ((c.trim z).highC c.idx) p = A.pull (c.trim z).ι (aeval c.panels p) := by
    rw [comp_aeval_apply]
    rfl
  rw [e]
  rfl

/-- Cost from the normal recurrence: for top arity, take the product of the linear inputs
(in panels and V), reduce modulo V times the normal expression at `-V`, take the coefficient
of `V^m` and integrate on C.
-/
def centerForm (p : Regalia S.Panel) : StencilForm S.dim (Width S.Panel) where
  table ls :=
    if ls.length = S.dim then
      c.proceeds z (lower z.m (p.normal hor (-ver)) (ls.map line).prod)
    else 0
  vanish h := ite_eq_right h
  perm h := by rw [h.length_eq, (h.map line).prod_eq]
  add x y ls := by simp [add_mul]; split <;> simp
  smul s x ls := by simp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
