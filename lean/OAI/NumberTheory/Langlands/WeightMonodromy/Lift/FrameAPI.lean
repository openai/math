module

public import OAI.ArithmeticGeometry.Langlands.FF.B.Galois
public import Mathlib.FieldTheory.Separable

/-!
# Semistable frame interface

The two matrices and splitting data used to interpolate a representation.
`P` goes in the direction from the representation to columns on the filtered
module; `Q` in the other direction (with the weight twist).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open ArithmeticGeometry.Langlands.FF Polynomial Filter Topology

variable [Theory] {p : ℕ} [Fact p.Prime]

abbrev Plus (p : ℕ) [Fact p.Prime] := Bt p (Cp p) .allPlus
abbrev Circle (p : ℕ) [Fact p.Prime] := Bt p (Cp p) .unit

namespace Frame

open RingTheory.Langlands

/-- Restriction. -/
def circle : Plus p →ₐ[ℚ_[p]] Circle p :=
  B.res p _ (Region.le_allPlus _)

variable (p)

/-- Log ratio between a root system and its translate. -/
def shift (g : Gp p) : Plus p :=
  let x := (Tilt.pFlat p).val
  pLog (B.teich p .allPlus ((g • x) / x))

/-- Galois action on polynomials in the log variable. -/
def galois (g : Gp p) : (Plus p)[X] →+* (Plus p)[X] :=
  eval₂RingHom (C.comp (B.galois _ g).toRingHom) (X + C (shift p g))

/-- Frobenius action on these polynomials. -/
def phi : (Plus p)[X] →+* (Plus p)[X] :=
  eval₂RingHom (C.comp (B.frob p _).toAlgHom.toRingHom) ((p : (Plus p)[X]) * X)

/-- Split to order `w` using the de Rham evaluation of log. -/
def jet (w : ℕ) : (Plus p)[X] →+* Circle p :=
  let x := (p : ℚ_[p])⁻¹ • B.teich p .unit (Tilt.pFlat p).val
  eval₂RingHom circle.toRingHom (∑ i ∈ Finset.range w, pLogTerm x i)

/-- Finite Frobenius orbit. -/
def FiniteFrob (x : Plus p) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ((B.frob p _) ^ n) x = x

variable {p} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Algebraic modulo `t^w` (using a separable annihilator). -/
def Algebraic (w : ℕ) (x : Circle p) : Prop :=
  ∃ q : ℚ_[p][X], q.Separable ∧ t p (Cp p) .unit ^ w ∣ aeval x q

/-- Splitting data on the circle. The entrywise statements only need to
hold to order `w`. -/
structure Split (w : ℕ) (P Q : Matrix ι ι (Plus p)[X]) where
  (A D : Matrix ι ι (Circle p))
  h : ι → ℕ
  bound (i) : h i ≤ w
  algebraic (i j) : Algebraic w (A i j)
  left (i j) : t p (Cp p) .unit ^ w ∣ (D * A - 1) i j
  row (i j) : t p (Cp p) .unit ^ h i ∣ (A * P.map (jet p w)) i j
  col (i j) : t p (Cp p) .unit ^ (w - h j) ∣ (Q.map (jet p w) * D) i j

end Frame

open _root_.OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Frame

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A semistable frame with effective weights bounded by `w`. -/
structure Frame (ρ : Gp p → Matrix ι ι ℚ_[p]) (w : ℕ) where
  (P Q : Matrix ι ι (Plus p)[X])
  (F N : Matrix ι ι (Plus p))
  finite_F (i j) : FiniteFrob p (F i j)
  finite_N (i j) : FiniteFrob p (N i j)
  left : Q * P = C (t p (Cp p) .allPlus ^ w) • (1 : Matrix ι ι (Plus p)[X])
  derivative_P : P.map derivative = N.map C * P
  derivative_Q : Q.map derivative = -(Q * N.map C)
  phi_P : F.map C * P.map (phi p) = P
  phi_Q : Q.map (phi p) = (p : ℚ_[p]) ^ w • (Q * F.map C)
  galois_P : ∀ᶠ g in 𝓝 1,
    P.map (galois p g) = P * (ρ g).map (algebraMap _ _)
  split : Split w P Q

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
