module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Axes
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Amp.Amplify
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Blocks
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.PointCount
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.FactorThrough
public import OAI.NumberTheory.Langlands.Valid

/-!
# Extraction interfaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp Amp OC AddMonoidAlgebra

/-- Successful return data at an ample value of R. -/
structure Desk where
  B : Base
  [valid : B.Valid]
  G : Type
  [finite : Finite G]
  [nonempty : Nonempty G]
  s : Scale
  r : Realization s B
  S : SectorRay B G
  good : S.Good
  p : Nat.Primes
  away : p ≠ S.r
  R : ℝ
  big : eta⁻¹ ≤ R
  c : ℝ
  sep (i j : G) : i ≠ j → 2 * (Nat.card G * R) < |c * S.δ i - c * S.δ j|
  W : ℝ
  W_ge : 1 ≤ W
  returns : ∃ τ ≤ eta, ∃ U, Back (axes r W) S p c U (τ * R * W) (R * W) (eta * W) τ

attribute [instance] Desk.valid Desk.finite Desk.nonempty

namespace Desk

variable (D : Desk)

lemma pos : 0 < D.R := (inv_pos.mpr eta_pos).trans_le D.big

abbrev H := axes D.r
abbrev E := shelf D.r
abbrev Cut (a : ℝ) := (D.E a).Cut

variable {a b : ℝ}

def align (a b t : ℝ) (U : D.Cut a) (V : D.Cut b) : Prop :=
  U.tensor V ≤ brackets D.r a b 1 t

abbrev Cheap (a : ℝ) (U : D.Cut a) :=
  Back (D.H a) D.S D.p D.c U (beta * D.R * a)
    (1 / 10^13 * D.R * a) (1 / 10^8 * a) (1 / 10^27)

abbrev Bond (n : ℕ) (N : ℝ) (a : ℝ) (U : D.Cut a) : Prop :=
  ∀ w : ℝ, n ≤ w → w ≤ N →
    ∃ T : D.Cut w,
      Admissible (D.H w) D.S D.p D.R D.c T ∧ (D.E w).Rational T ∧
      D.align w a (w / 1000) T U ∧ D.align a w (w / 1000) U T

def rk {a} (U : D.Cut a) : ℝ := D.B.R.rank U.obj
def ht (a) (U : D.Cut a) : ℝ := ((D.E a).d U).toReal

abbrev Compare (n : ℕ) (ρ : ℝ) (q : Nat.Primes) :=
  Compared D.H (brackets D.r) D.S D.p D.R D.c n ρ q

def sample (n : ℕ) (C N : ℝ) : Prop :=
  ∃ (m : ℝ) (U : D.Cut m), 3 * N < m ∧
    D.Cheap m U ∧ (D.E m).Rational U ∧ -(N * C * D.rk U) ≤ D.ht m U ∧
    D.align m m 1 U U ∧ D.Bond n N m U

def hop (F : ℤ[PairN]) (h j : ℕ) (a b : ℝ) :=
  D.r.map (F := ⊥) (bin D.s a) (bin D.s b) (hopM D.s F h j a b)

abbrev atJet (a : ℝ) (U : D.Cut a) (K : GField) (y : Option K) : Prop :=
  U ≤ jet D.r a (coords y) 2

end Desk

/-- Alignment output of the price argument. -/
class SampleAPI : Prop where
  get (D : Desk) : ∃ n : ℕ, 1000 ≤ n ∧ ∃ C, ∀ N : ℝ, n ≤ N → D.sample n C N

variable (D : Desk)

/-- Generic consequences of one shortening by the auxiliary polynomial.
Either no rank is lost, or alignment forces support at one of its roots. -/
class LoadAPI : Prop where
  step {h F} (hf : Auxiliary h F) (K : GField)
    {l : List (Option K)} {z : K} (fac : integerForm K F = assemble l z)
    (hl : l.length = h) (hz : IsUnit z)
    (D : Desk) {a b m : ℝ} (hb : a - 1 = b) (ha : 3 < a)
    {n : ℕ} {N : ℝ} {J : D.Cut a} {U : D.Cut m}
    (hj : D.Bond n N a J) (al : D.align a m 1 J U)
    (no : ∀ y ∈ l, ¬ D.atJet m U K y) :
    let V := (D.hop F h 1 a b).push J
    D.Bond n N b V ∧ D.align b m 1 V U ∧ D.rk V = D.rk J

/-- Loss on reduction for maps shortening by the auxiliary polynomial.
One flight at fixed ρ. -/
structure Flight (F : ℤ[PairN]) (h : ℕ) (ρ : ℝ) where
  loss (q : Nat.Primes) (j : ℕ) (a b : ℝ) (U : D.Cut a) : ℝ
  step {a b : ℝ} (hb : a - 1 = b) {J : D.Cut a}
    (rat : (D.E a).Rational J) (V : D.Cut b)
    (hv : V = (D.hop F h 1 a b).push J) (hr : D.rk V = D.rk J) :
    (D.E b).Rational V ∧
      ∀ P : Finset Nat.Primes,
        (∑ q ∈ P, loss q 1 a b J) ≤ D.ht b V - D.ht a J + 4 * D.rk J
  zero (q a J) : loss q 0 a a J = 0
  chain {a b c : ℝ} {q : Nat.Primes} {j : ℕ}
    (hb : a - 1 = b) (hc : b - j = c)
    {J : D.Cut a} (rat : (D.E a).Rational J) :
    loss q (j + 1) a c J ≤
      loss q 1 a b J + loss q j b c ((D.hop F h 1 a b).push J)
  hit {q : Nat.Primes} {n : ℕ} {N a b : ℝ} (hn : 1000 ≤ n)
    (hq : D.Compare n ρ q) (hw : q.val * (n : ℝ) ≤ N)
    (ha : N ≤ a) {J : D.Cut a}
    (rat : (D.E a).Rational J) (bond : D.Bond n N a J)
    {d : ℕ} (hb : a - d = b) (ok : BlockOK n F h q d) :
    reward ρ q * D.rk J ≤ loss q d a b J

/-- Prime-field tests, local kernels and local losses. -/
class OpenAPI : Prop where
  flight (D : Desk) {F h} (hf : Auxiliary h F) {ρ : ℝ}
    (hp : 0 < ρ) (hs : ρ < 1 / 10^4) : Nonempty (Flight D F h ρ)
  mass (D : Desk) {n : ℕ} (hn : 1000 ≤ n) {ρ : ℝ}
    (hp : 0 < ρ) (hs : ρ < 1 / 10^4)
    {q : Nat.Primes} (hq : D.Compare n ρ q)
    {N m : ℝ} (hw : q.val * (n : ℝ) ≤ N) (hm : 3 * N < m) {U : D.Cut m}
    (rat : (D.E m).Rational U) (pos : 0 < D.rk U) (bond : D.Bond n N m U)
    (K : GField) (x : K) (hx : D.atJet m U K (some x))
    (unit : ∀ v : AbovePrime K q, v.1.toPlace.abv x = 1) :
    0.98 ≤ PointCount.mass q x

/-- Valuation windows. -/
class WindowAPI : Prop where
  sizes (D : Desk) (K : GField) (y : Option K)
    (h : ∀ C : ℝ, ∃ m, C ≤ m ∧ ∃ U, D.Cheap m U ∧ D.atJet m U K y) :
    ∃ x ≠ (0 : K), y = some x ∧ Nat.card D.G ≤ sizes K x D.S.r

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
