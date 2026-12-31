module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.WallCrop

/-!
# Reading crop row masses on counter symbols

Supporting lemma for P4 marker center acceptance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG

namespace Desk

open MvPolynomial

variable (P : Desk)

lemma derivs_induction (p : P.Poly) {motive : P.Poly → Prop}
    (derivs : ∀ xs : List _, motive (xs.map P.deriv).prod)
    (add : ∀ p q, motive p → motive q → motive (p+q))
    (smul : ∀ (z : ℂ) p, motive p → motive (z • p)) :
    motive p := by
  suffices ∀ xs : List _, motive ((xs.map P.deriv).prod * p) by simpa using this []
  induction p using MvPolynomial.induction_on with
  | C z => intro xs; rw [mul_comm,C_mul']; exact smul _ _ (derivs _)
  | add p q i j => intro xs; rw [mul_add]; exact add _ _ (i xs) (j xs)
  | mul_X p i ih =>
    classical
    intro xs
    have e : Lab.rc (Euler.axis i) = Euler.axis i := by
      ext j
      by_cases h : j = i <;> simp [h,Euler.axis_eq_single]
    have e' : P.deriv (Euler.axis i) = X i := by rw [deriv,e,Euler.dir_axis]
    have h := ih (Euler.axis i :: xs)
    rwa [List.map_cons,List.prod_cons,e',mul_comm (X i),mul_assoc,mul_comm (X i)] at h

def gloss (f : List (P.ι → ℝ) → ℝ) : P.Poly →ₗ[ℂ] ℂ :=
  (basisMonomials P.ι ℂ).constr ℂ fun d =>
    f (d.toMultiset.toList.map Euler.axis)

lemma gloss_mon (f : List (P.ι → ℝ) → ℝ) (d) :
    P.gloss f (monomial d 1) = f (d.toMultiset.toList.map Euler.axis) := by
  rw [gloss,show monomial d (1 : ℂ) = basisMonomials _ _ d by rw [coe_basisMonomials],Module.Basis.constr_basis]

structure Air (f : List (P.ι → ℝ) → ℝ) : Prop where
  perm {xs ys : List _} : xs.Perm ys → f xs = f ys
  add x y xs : f ((x+y) :: xs) = f (x :: xs) + f (y :: xs)
  smul (r : ℝ) x xs : f ((r • x) :: xs) = r • f (x :: xs)

namespace Air

variable {P} {f : List (P.ι → ℝ) → ℝ} (h : P.Air f)
include h

lemma fill (x) : P.Air (fun xs => f (xs ++ [x])) where
  perm he := h.perm (he.append_right _)
  add y z xs := h.add y z (xs ++ [x])
  smul r y xs := h.smul r y (xs ++ [x])

lemma gloss_fill (x) :
    (P.gloss f).comp (LinearMap.mulLeft ℂ (P.deriv x)) =
      P.gloss (fun xs => f (xs ++ [x])) := by
  apply (basisMonomials P.ι ℂ).ext
  intro d
  rw [coe_basisMonomials,LinearMap.comp_apply,LinearMap.mulLeft_apply,gloss_mon]
  let xs := d.toMultiset.toList.map (Euler.axis (k := ℝ))
  let L : (P.ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y => f (y :: xs)
      map_add' := fun y z => h.add y z xs
      map_smul' := fun r y => h.smul r y xs }
  let := Fintype.ofFinite P.ι
  rw [h.perm (List.perm_append_comm (l₁ := xs) (l₂ := [x]))]
  change _ = (L x : ℂ)
  rw [← Euler.map_axis_expansion L x, Complex.ofReal_sum, deriv, Euler.dir_apply,
    Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, map_smul, Lab.rc_apply, X, monomial_mul_monomial, mul_one, gloss_mon,
    smul_eq_mul, smul_eq_mul, Complex.ofReal_mul]
  congr 2
  apply h.perm
  change List.Perm _ ((i :: d.toMultiset.toList).map Euler.axis)
  apply List.Perm.map
  apply Multiset.coe_eq_coe.mp
  simp
  rw [← Multiset.cons_coe, Multiset.coe_toList]

lemma gloss_derivs (xs : List _) :
    P.gloss f (xs.map P.deriv).prod = f xs := by
  induction xs generalizing f with
  | nil => simpa using P.gloss_mon f 0
  | cons x xs ih =>
    rw [List.map_cons,List.prod_cons]
    change ((P.gloss f).comp (LinearMap.mulLeft ℂ (P.deriv x))) _ = _
    rw [h.gloss_fill, ih (h.fill x), h.perm List.perm_append_comm]
    rfl

end Air
end Desk

namespace Wall.Counter

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
  (Q : Counter S σ)

/-- Complex-linear extension of row mass to polynomials in labels. -/
def wick (C : Q.M.Crop) (i : C.ι) : Q.desk.Poly →ₗ[ℂ] ℂ :=
  Q.desk.gloss (fun xs => C.mass (xs.map Q.H) i)

/-- The symbol evaluation vanishes whenever the desk can prove it should, on
rows meeting all the required supports. -/
def Waxy (C : Q.M.Crop) : Prop :=
  ∀ {r p}, Q.desk.ZeroOn r p →
    ∀ i, (∀ d ∈ r, (C.row i).eval (Q.costs.eCost d) ≠ 0) →
      Q.wick C i p = 0

variable {C : Q.M.Crop} (h : C.Honest)
include h

lemma wick_derivs (i : C.ι) (xs : List _) :
    Q.wick C i (xs.map Q.desk.deriv).prod = C.mass (xs.map Q.H) i := by
  unfold wick; apply Desk.Air.gloss_derivs
  exact {
    perm he := h.cup_perm (he.map _) i
    add x y xs := by simp only [List.map_cons, map_add, h.cup_add]
    smul r x xs := by simp only [List.map_cons, map_smul, h.cup_smul, smul_eq_mul]
  }

lemma wick_pow (i : C.ι) (x : Q.ι → ℝ) :
    Q.wick C i (Q.desk.deriv x ^ C.dim) = C.load (Q.H x) i := by
  simpa [Farm.Crop.load] using Q.wick_derivs h i (List.replicate C.dim x)

lemma wick_v (i : C.ι) (xs : List _) (d : Q.E) :
    Q.wick C i (Q.desk.deriv (Q.desk.v d) * (xs.map Q.desk.deriv).prod) =
      C.mass (Q.M.cl (Q.costs.eCost d) :: xs.map Q.H) i := by
  simpa using Q.wick_derivs h i (Q.desk.v d :: xs)

lemma wick_ibp (d e : Q.E) (p : Q.desk.Poly) :
    ∑ i, (C.row i).eval (Q.costs.eCost d) *
        Q.wick C i (Q.desk.deriv (Q.desk.v e) * p) =
    ∑ i, (C.row i).eval (Q.costs.eCost e) *
        Q.wick C i (Q.desk.deriv (Q.desk.v d) * p) := by
  induction p using Q.desk.derivs_induction with
  | derivs xs =>
    simp_rw [Q.wick_v h]
    exact_mod_cast h.ibp (Q.costs.eCost d) (Q.costs.eCost e) (xs.map Q.H)
  | add _ _ i j => simp_rw [mul_add,map_add,mul_add,Finset.sum_add_distrib,i,j]
  | smul z _ i => simp_rw [mul_smul_comm,map_smul,mul_smul_comm,← Finset.smul_sum,i]

end Wall.Counter

end OAI.NumberTheory.Langlands.LatticeModifications
