module

public import OAI.ArithmeticGeometry.Langlands.Cyclo
public import OAI.NumberTheory.Langlands.QpBar
public import OAI.NumberTheory.Langlands.FRep.Defs

/-!
# Tate twists
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

variable (K : Type) [Field K] (p : ℕ) [Fact p.Prime]

/-- Integral power of the cyclotomic character as a character into the coefficient field. -/
def cycloPowOver (E : Type) [Field E] [Algebra ℚ_[p] E] (n : ℤ) :
    AbsGal K →* E where
  toFun g := (algebraMap ℚ_[p] E (cycloQ K p g)) ^ n
  map_one' := by simp
  map_mul' x y := by simp [mul_zpow]

theorem cycloPowOver_apply (E : Type) [Field E] [Algebra ℚ_[p] E]
    (n : ℤ) (g : AbsGal K) :
    cycloPowOver K p E n g = (algebraMap ℚ_[p] E (cyclo K p g).val) ^ n := rfl

theorem cycloPowOver_apply' (E : Type) [Field E] [Algebra ℚ_[p] E]
    (n : ℤ) (g : AbsGal K) :
    cycloPowOver K p E n g = (algebraMap ℚ_[p] E (cycloQ K p g)) ^ n := rfl

/-- Integral power of the cyclotomic character. -/
abbrev cycloPow (n : ℤ) : AbsGal K →* QpBar p :=
  cycloPowOver K p (QpBar p) n

/-- Tate line. -/
@[instance_reducible]
def FRep.tateLine (n : ℤ) : FRep (QpBar p) (AbsGal K) :=
  FRep.line (cycloPow K p n)

variable {K p}

/-- Tate twist. Same underlying space. -/
@[instance_reducible]
def FRep.tate (X : FRep (QpBar p) (AbsGal K)) (n : ℤ) :
    FRep (QpBar p) (AbsGal K) :=
  X.twist (cycloPow K p n)

end OAI.NumberTheory.Langlands
