module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Paint
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Spread.AwayInput
public import OAI.ArithmeticGeometry.Langlands.Adic.SharpClose
public import OAI.NumberTheory.Langlands.Tilt.Kummer
public import OAI.NumberTheory.Langlands.Ainf.Gauss

/-!
# Integral period matrices

Input API for matrices modulo ([p-flat],p^h). We only need representatives
at each height separately, not in an integral rectangle inverse limit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open ArithmeticGeometry.Langlands

namespace Paint

variable (p : ℕ) [Fact p.Prime]
variable {E : Type} [Field E] [NumberField E]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {d : ℕ} (S : Sheet E G d)

def barrier : Paint p S :=
  scalar S (WittVector.teichmuller p (Tilt.pFlat p))

variable {p S}

/-- Equation modulo ([p-flat],p^h). We use even though the paint has two
components: for convenience the chosen period entries are zero away. -/
def Edge (h : ℕ) (A B : BoxMat d (Paint p S)) : Prop :=
  ∀ i j, ∃ a b, A i j - B i j = barrier p S * a + p ^ h * b

end Paint

open Matrix

variable (P : Spread)
variable (S : Sheet P.E (AbsGal P.F) P.d)

local notation "Ct" => Tilt P.p (Cp P.p)

/-- Raw entries for integral periods. `V` is an inverse up to scalar.
`c` are correction coefficients for positive powers of monodromy.
Only c(1) needs to be invertible horizontally. -/
structure WPeriod where
  U : BoxMat P.d (Paint P.p S)
  V : BoxMat P.d (Paint P.p S)
  delta : AinfC P.p
  c : ℕ → AinfC P.p

namespace WPeriod

variable {P S} (W : WPeriod P S)

/-- The coefficient matrix for a tag k, given an endomorphism. -/
def block (y : AinfC P.p →+* AinfC P.p) (k : ℕ) : BoxMat P.d (Paint P.p S) :=
  (if k = 0 then 1 else Paint.scalar S (W.c k)) •
    ((Paint.ofO P.p S).mapMatrix S.N ^ k * (Paint.map S y).mapMatrix W.U)

/-- Accuracy at height h; K controls the Gauss range, depth loss
and required sharp accuracy. `z` is the chosen uniformizer system
for the Kummer coordinate. -/
structure Valid (z : Ct) (K h : ℕ) : Prop where
  right : Paint.Edge h (W.U * W.V) (Paint.scalar S W.delta • 1)
  left : Paint.Edge h (W.V * W.U) (Paint.scalar S W.delta • 1)
  low (r : ℕ) (hr : K * (r + 1) ≤ h) :
    Ainf.Low ((P.p : ℝ) ^ r) W.delta (K * ((r : ℝ) + 1)) ∧
    Ainf.Low ((P.p : ℝ) ^ r) (W.c 1) (K * ((r : ℝ) + 1))
  frob (j : ℕ) :
    Paint.Edge h
      (proj S.co * (Paint.map S (Witt.frob ^ (P.f * j)).toRingHom).mapMatrix W.U)
      ((Paint.ofO P.p S).mapMatrix (S.power j) * W.U)
  move (y : Ct →+* Ct) (hy : ∀ x, ‖y x‖ = ‖x‖)
      (i : AbsGal P.L)
      (hc : Adic.SharpClose y (P.base.galMap i) ((K : ℝ) * ((h : ℝ) + 1)^2))
      (u : ℕ) (hu : (P.p : ℤ_[P.p]) ^ h ∣ u - Tilt.kummer z (P.base.galMap i))
      (l : ℕ) (hl : P.d ≤ l) :
    Paint.Edge h
      (W.U * (Paint.ofO P.p S).mapMatrix (S.A (P.loc.galMap i)))
      (∑ k : Fin l, ((u : Paint P.p S) ^ k.val) •
        W.block (WittVector.map (unitBall.map y fun x => (hy x).le)) k.val)

end WPeriod

/-- Period hypothesis for one sheet at p. -/
def Spread.HasWPeriods : Prop :=
  ∀ (z : Ct) (e : ℕ), 0 < e → Depth P.p z (1 / e) →
    (∀ i, P.base.galMap i • z.sharp = z.sharp) →
      ∃ K : ℕ, 0 < K ∧ ∀ h : ℕ, ∃ W : WPeriod P S, W.Valid z K h

/-- Both sheets at p have the integral periods. If the second sheet
is away from p, it need only satisfy the direct coinvariant law. -/
structure PeriodInput (P : Spread) : Prop where
  first : P.HasWPeriods P.first
  second (h : P.second.ell = P.p) : P.HasWPeriods P.second
  away (h : P.second.ell ≠ P.p) : P.AwayInput

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
