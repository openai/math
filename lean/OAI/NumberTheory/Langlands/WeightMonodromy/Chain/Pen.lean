module

public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
public import OAI.NumberTheory.Langlands.Tensor.Pressure.Basic
public import OAI.NumberTheory.Langlands.Bose.ProbeBasic
public import Mathlib.Algebra.Polynomial.AlgebraMap
import OAI.NumberTheory.Langlands.Tensor.BasicOps

/-!
# Scalar pressure sheet over an arbitrary background

Seam experiment: extend probes and tests by an extra polynomial variable,
with a coefficient tap at the root and scored power legs. An exposed face
in the tensor kills nonconstant terms of deformed probes. This gives
an inequality for the deformed price, and in the undeformed case a
product-structure formula.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Pen

open Tensor Bose Polynomial

variable {E A K I : Type}

/-- Product of many sheets. -/
lemma prod_mk [CommMonoid A] {D : Type} [Countable D] [inst : Fintype I]
    (t : I → SFormat E D) (v : I → D → A) :
    (∏ i, Sheet.mk (t i) (v i)) =
      Sheet.mk (.pi t) (fun j => ∏ i, v i (j i)) := by
  revert I
  apply Fintype.induction_empty_option
  · intro I I' _ e ih t v
    let := Fintype.ofEquiv I' e.symm
    rw [← e.prod_comp, ih (fun i => t (e i)) (fun i => v (e i))]
    symm
    apply Sheet.reindex (e.symm.arrowCongr (.refl _))
    · intro x i j; exact e.forall_congr fun _ => Iff.rfl
    · intro i
      simp only [SFormat.pi_score, finsum_eq_sum_of_fintype]
      exact e.sum_comp (fun j => (t j).score (i j))
    · intro i; exact e.prod_comp (fun j => v j (i j))
  · intro t v
    rw [Finset.prod_of_isEmpty, Sheet.one_def,Sheet.singleton]
    apply Sheet.reindex (Equiv.ofUnique _ _) <;> simp [finsum_eq_sum_of_fintype]
  · intro I _ ih t v
    rw [Fintype.prod_option, ih (fun i => t (some i)) (fun i => v (some i)), Sheet.mk_mul]
    symm
    apply Sheet.reindex Equiv.piOptionEquivProd
    · intro x i j; simp [Option.forall]
    · intro i; simp [finsum_eq_sum_of_fintype,Fintype.sum_option]
    · intro i; rw [Fintype.prod_option]; rfl

variable [Field K] [CommRing A] [Algebra K A]
variable [Fintype I]

/-- Add a polynomial root coefficient leg to a background. -/
def extend (w : Back E K A) (r : E) (R : ℕ → ℝ) : Back E K (Polynomial A) :=
  w.zipWith (Sheet.mk (.single r R) id) fun g n => g.comp ((lcoeff A n).restrictScalars K)

/-- Its polynomial input legs, as probes on an element. -/
def legs (x : I → E) (S : I → ℕ → ℝ) (z : A) :=
  ∏ i, Sheet.mk (.single (x i) (S i)) (fun k => z ^ k)

omit [Field K] [Algebra K A] in
lemma legs_eq (x : I → E) (S : I → ℕ → ℝ) (z : A) :
    legs x S z =
      Sheet.mk (.pi fun i => .single (x i) (S i)) (fun j => z ^ (∑ i, j i)) := by
  simpa [legs,Finset.prod_pow_eq_pow_sum] using prod_mk (fun i => .single (x i) (S i))
    (fun _ k => z ^ k)

omit [Field K] [Algebra K A] in
lemma map_legs {F B : Type} [CommRing B] [FunLike F A B] [MonoidHomClass F A B]
    (f : F) (x : I → E) (S : I → ℕ → ℝ) (z : A) :
    (legs x S z).map f = legs x S (f z) := by simp [legs_eq]

variable (r : E) (x : I → E) (R : ℕ → ℝ) (S : I → ℕ → ℝ)

private lemma apply_extend {α β} [Countable α] [Countable β]
    (s : SFormat E α) (g : α → A →ₗ[K] K)
    (t : SFormat E β) (z : β → Polynomial A) :
    (extend (Sheet.mk s g) r R).applyTo (Sheet.mk t z * legs x S X) =
      Sheet.mk ((s.prod t).prod (Pressure.shape r x R S))
        (fun i => g i.1.1 ((z i.1.2 * X ^ (∑ j, i.2.2 j)).coeff i.2.1)) := by
  simp only [extend,Back.applyTo,legs_eq,Sheet.mk_mul,Sheet.zipWith_mk]
  apply Sheet.reindex (.prodProdProdComm ..)
  · exact fun _ _ _ => and_and_and_comm
  · exact fun _ => add_add_add_comm ..
  · exact fun _ => rfl

/-- Exact factorization in the undeformed case. -/
lemma factor (w : Back E K A) (u : Sheet E A) :
    (extend w r R).applyTo (u.map C * legs x S X) =
      w.applyTo u * Pressure.sheet r x R S := by
  induction w using Sheet.inductionOn
  induction u using Sheet.inductionOn
  rw [Sheet.map_mk,apply_extend]
  rw [Back.applyTo,Sheet.zipWith_mk,Pressure.sheet,Sheet.mk_mul]
  refine congrArg _ (funext fun i => ?_)
  rw [coeff_C_mul_X_pow,Pressure.entry]
  split <;> simp

private lemma localSum :
    (Pressure.shape r x R S).fmt.LocalSum (fun i => i.1 - (↑(∑ j, i.2 j) : ℝ)) :=
  (Pressure.shape r x (fun n => n) (fun _ n => -n)).valid.congr fun _ => by
    simp [Pressure.shape_score,sub_eq_add_neg]

/-- Face bound in the deformed case: project the probe to its shadow. -/
lemma face {p : Price E K} {τ : Tariff K} (hp : p.SheetLaw τ)
    (w : Back E K A) (u : Sheet E (Polynomial A)) :
    p.cost (w.applyTo (u.map constantCoeff)) + p.cost (Pressure.sheet r x R S) ≤
      p.cost ((extend w r R).applyTo (u * legs x S X)) := by
  induction w using Sheet.inductionOn
  induction u using Sheet.inductionOn
  rw [← hp.mul,apply_extend]
  rw [Back.applyTo, Sheet.map_mk, Sheet.zipWith_mk,Pressure.sheet,Sheet.mk_mul,hp.cost_mk,hp.cost_mk]
  refine le_trans (le_of_eq (congrArg _ ?_))
    (hp.face_le _ _ ((localSum r x R S).comp Prod.snd (fun y => ⟨y,fun _ _ h => ?_⟩)) 0 ?_)
  · funext i
    simp only [Pressure.entry,Set.indicator,Set.mem_ofPred_eq, sub_eq_zero, Nat.cast_inj]
    split
    · rename_i e; rw [e, coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self, mul_one]
      rfl
    · rw [mul_zero]
  · exact h.2
  · intro i hi
    rw [sub_nonneg,Nat.cast_le]
    by_contra h
    exact hi (by rw [coeff_mul_X_pow',ite_eq_right h,map_zero])

end OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Pen
