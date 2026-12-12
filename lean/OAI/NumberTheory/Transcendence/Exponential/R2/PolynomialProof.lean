module

public import OAI.NumberTheory.Transcendence.Exponential.R2.Polynomial

noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.R2.PolynomialTester

open Matrix Groups MvPolynomial

variable {K : IntermediateField ℚ ℂ} {S : Set Nat.Primes} {ι : Type} {n : ι → FI}

lemma Formula.eval [NumberField K] {m : FI} {f} (e : Formula K S n m f)
    (X : Family K S n) (h : ∀ i, Expression (X i)) : Expression (f X) := by
  induction e with
  | single e =>
    induction e with
    | unit => exact .unit
    | var i => exact h i
    | tens _ _ ih jh => exact .tens ih jh
  | sum _ _ ih jh => exact .sum ih jh

def val (X : Family K S n) : MvPolynomial (Coord n) qbar →ₐ[qbar] ℂ :=
  aeval fun i => (X i.1).P i.2.1 i.2.2

variable (K S)

def Single (p : MvPolynomial (Coord n) qbar) : Prop :=
  ∃ (m : FI) (f : Family K S n → System K S m) (i j : m) (c : qbar),
    Tensor K S n m f ∧ ∀ X, val X p = (c : ℂ) * (f X).P i j

lemma single (s : Coord n →₀ ℕ) (c : qbar) : Single K S (monomial s c) := by
  apply induction_on_monomial
  · intro a
    refine ⟨_,_,(),(),a,.unit,fun X => ?_⟩
    rw [val, aeval_C]
    change (a : ℂ) = (a : ℂ) * (1 : Matrix Unit Unit ℂ) () ()
    rw [Matrix.one_apply_eq, mul_one]
  · rintro p k ⟨_,_,i,j,d,e,E⟩
    refine ⟨_,_,(i,k.2.1),(j,k.2.2),d,.tens e (.var k.1),fun X => ?_⟩
    rw [map_mul, E, mul_assoc, val, aeval_X]
    rfl

lemma build (p : MvPolynomial (Coord n) qbar) :
    ∃ (m : FI) (f : Family K S n → System K S m) (a : m → qbar) (v : m → ℤ),
      Formula K S n m f ∧
      ∀ X, row (f X) a ⬝ᵥ (fun i => (v i : ℂ)) = val X p := by
  induction p using induction_on' with
  | monomial s c =>
    obtain ⟨m,f,i,j,d,e,E⟩ := single K S s c
    refine ⟨m,f,(fun k => if k = i then d else 0),
      (fun k => if k = j then 1 else 0),.single e,fun X => ?_⟩
    rw [E]
    simp [row, vecMul, dotProduct, apply_ite]
  | add p q ih jh =>
    obtain ⟨m,f,a,v,e,F⟩ := ih
    obtain ⟨n',g,b,w,h,G⟩ := jh
    refine ⟨_,_,Sum.elim a b,Sum.elim v w,.sum e h,fun X => ?_⟩
    rw [map_add, ← F, ← G]
    simp [row, vecMul, dotProduct, Fintype.sum_sum_type]

public theorem assemblyStep (h : Archimedean) : PolynomialTester := by
  intro K _ S ι n p
  obtain ⟨m,f,a,v,e,E⟩ := build K S p
  refine ⟨m,f,a,v,e,fun X => ⟨?_,fun hf => ?_⟩⟩
  · rw [test, Matrix.map_one, vecMul_one]
    exact E X
    all_goals simp
  · have g := e.eval X hf
    exact ⟨g,h _ _ _ g⟩

end OAI.NumberTheory.Transcendence.Exponential.R2.PolynomialTester
