module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductTower
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.Profile.Thin

/-!
# Sections and degree in a product system
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open Filter

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {X : B.R.N}

namespace Atlas

variable (A : T.Atlas) [A.Valid] {w v : ℝ}

/-- Tape source as a neutral wire. -/
@[instance_reducible] def wire (hw : 0 ≤ w) : B.R.N :=
  (A.tapeValid.neutral hw).inN

/-- Radix arrow, used when w ≤ v. -/
def rad (p : Nat.Primes) (hw : 0 ≤ w) (hv : 0 ≤ v) : Mor (A.wire hw) (A.wire hv) :=
  A.tape.radT p w v

/-- Kernel on one axis. -/
def kernel (y : J) (hw : 0 ≤ w) (f : Profile T.K) : (T.prod J).pred (A.wire hw) :=
  T.enter y (A.label.kernel w f)

/-- One test for sections. -/
def test (y : J) (hw : 0 ≤ w) (p : (T.prod J).pred X)
    (f : Profile T.K) (z : T.Z) : (T.prod J).pred (X ⊗ₒ A.wire hw) :=
  (T.prod J).ten.cyl (A.wire hw) (T.actAt y z p) ⊔
    (T.prod J).ten.lcyl X (A.kernel y hw (f.right z))

/-- Test criterion. -/
def IsSection (y : J) (hw : 0 ≤ w) (p : (T.prod J).pred X)
    (q : (T.prod J).pred (X ⊗ₒ A.wire hw)) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ f in Profile.thin T.K, ∀ z,
    gap q (A.test y hw p f z) ≤ A.tape.mult * f.mass * ε

/-- Sections along an axis, intrinsically via leakage criterion. -/
def sections (y : J) (hw : 0 ≤ w) (p : (T.prod J).pred X) :
    (T.prod J).pred (X ⊗ₒ A.wire hw) :=
  Tape.Label.greatest (A.IsSection y hw p)

end Atlas

/-- Degree along an axis. Defined via sections; it will suffice to take any one
valid atlas. -/
def d (T : Tower B) (y : J) (p : (T.prod J).pred X) : EReal :=
  ⨅ (A : T.Atlas) (_ : A.Valid) (w : ℝ) (hw : 0 ≤ w),
    ((rk (A.sections y hw p) / A.tape.mult - w * rk p : ℝ) : EReal)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
