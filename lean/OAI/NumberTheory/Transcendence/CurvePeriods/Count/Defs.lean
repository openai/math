module

public import Mathlib.Analysis.Polynomial.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Polynomial.Content

/-!
# Prescribing conjugates: setup

See “Counting conjugates in shrinking balls” in the sharp approximation paper.
This file defines the data, counts, densities (with the choices of coordinate
rows, and including finite primes with the radius rounding), and conclusions.

A constant term prescription is encoded by a nonzero `Family.c`.
The Galois condition is stated as existence of all permutations by
automorphisms of the splitting field over ℚ, on d distinct roots.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Polynomial

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Count

/-! ## Families -/

/-- Degree, monicity flag, prescribed constant (0 if none). -/
structure Family where
  d : ℕ
  dpos : 0 < d
  monic : Bool
  c : ℤ
  fixed : c ≠ 0 → monic = true ∧ 2 ≤ d

namespace Family

def primitive (d : ℕ) (hd : 0 < d) : Family := ⟨d, hd, false, 0, by simp⟩

def monicFree (d : ℕ) (hd : 0 < d) : Family := ⟨d, hd, true, 0, by simp⟩

def prescribed (d : ℕ) (hd : 2 ≤ d) (c : ℤ) : Family :=
  ⟨d, by omega, true, c, fun _ ↦ ⟨rfl, hd⟩⟩

variable (F : Family)

/-- Conditions before imposing primitivity. -/
structure Member (f : ℤ[X]) : Prop where
  degree : f.natDegree = F.d
  lc : 0 < f.leadingCoeff
  monic : F.monic = true → f.Monic
  coeff : F.c ≠ 0 → f.coeff 0 = F.c

def family : Set ℤ[X] := {f | F.Member f ∧ f.IsPrimitive}

def lo : ℕ := if F.c = 0 then 0 else 1
def hi : ℕ := if F.monic then F.d - 1 else F.d

/-- Number of free coefficients. -/
def n : ℕ := (F.hi + 1) - F.lo

def slot (i : Fin F.n) : ℕ := F.lo + i

variable {R : Type} [CommRing R]

def base : R[X] := (if F.monic then X ^ F.d else 0) + C (F.c : R)

def Q : (Fin F.n → R) →ₗ[R] R[X] :=
  ∑ i, (monomial (F.slot i)).comp (LinearMap.proj i)

def poly (x : Fin F.n → R) : R[X] := F.base + F.Q x

end Family

/-- Full symmetric group on the roots. -/
def HasFullGaloisGroup {K : Type} [Field K] (f : K[X]) : Prop :=
  (f.rootSet f.SplittingField).ncard = f.natDegree ∧
    ∀ π : Equiv.Perm (f.rootSet f.SplittingField),
      ∃ σ : f.SplittingField ≃ₐ[K] f.SplittingField,
        ∀ x : f.rootSet f.SplittingField, σ (x : f.SplittingField) = π x

def symmetric (f : ℤ[X]) : Prop := HasFullGaloisGroup (f.map (algebraMap ℤ ℚ))

/-- Truncated nearest-root distance. -/
def D {K : Type} [NormedField K] (f : ℤ[X]) (ξ : K) : ℝ :=
  sInf (insert 1 {z | ∃ x : K, aeval x f = 0 ∧ z = dist ξ x})

/-! ## Targets and rates -/

/-- A tuple of targets at one place. -/
structure Targets (K : Type) where
  k : ℕ
  ξ : Fin k → K

namespace Targets

variable {K : Type}

/-- The determinant condition from the final remark. -/
def Spark [Field K] [CharZero K] (T : Targets K) (d : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (e : I ↪ Fin T.k)
    (P : I → ℚ[X]), LinearIndependent ℚ P → (∀ j, (P j).natDegree ≤ d) →
      (Matrix.of fun i j ↦ aeval (T.ξ (e i)) (P j)).det ≠ 0

/-- The valuation constraints, in multiplicative notation
(`‖c‖ ≤ ∏ ‖ξ‖` is `v(c) ≥ ∑ v(ξ)`). -/
def ValOK [NormedField K] (T : Targets K) (F : Family) : Prop :=
  (F.monic = true → ∀ i, ‖T.ξ i‖ ≤ 1) ∧
    (F.c ≠ 0 → ‖(F.c : K)‖ ≤ ∏ i, ‖T.ξ i‖)

/-- A primitive local polynomial as required for positivity.
We don't require exact degree in the first family. -/
def Witness [NormedField K] (T : Targets K) (F : Family) : Prop :=
  ∃ f : K[X], f.natDegree ≤ F.d ∧
    (F.monic = true → f.coeff F.d = 1) ∧
    (F.c ≠ 0 → f.coeff 0 = (F.c : K)) ∧
    f.supNorm = 1 ∧
    ∀ i, f.eval (T.ξ i) = 0 ∧ (derivative f).eval (T.ξ i) ≠ 0

end Targets

scoped instance factPrime (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.property⟩
abbrev Local (p : Nat.Primes) := ℚ_[(p : ℕ)]

/-- Global target data. -/
structure System (S : Finset Nat.Primes) where
  arch : Targets ℝ
  finite : ∀ p : S, Targets (Local p)

variable {S : Finset Nat.Primes}

namespace System

variable (T : System S)

def InFields (E : IntermediateField ℚ ℝ) (Ep : ∀ p : S, IntermediateField ℚ (Local p)) :
    Prop :=
  (∀ i, T.arch.ξ i ∈ E) ∧ ∀ p i, (T.finite p).ξ i ∈ Ep p

structure Size (F : Family) : Prop where
  arch : T.arch.k < F.n
  finite : ∀ p, (T.finite p).k ≤ min F.n F.d

/-- Main case of the count theorem. -/
structure Independent (F : Family) : Prop where
  size : T.Size F
  arch : AlgebraicIndependent ℚ T.arch.ξ
  finite : ∀ p, AlgebraicIndependent ℚ (T.finite p).ξ
  valOK : ∀ p, (T.finite p).ValOK F

/-- More general case from the final remark. -/
structure General (F : Family) : Prop where
  size : T.Size F
  arch : T.arch.Spark F.d
  finite : ∀ p, (T.finite p).Spark F.d
  witness : ∀ p, (T.finite p).Witness F

abbrev Index := Fin T.arch.k ⊕ (Σ p, Fin (T.finite p).k)

abbrev Rate := T.Index → ℝ

def distance (f : ℤ[X]) : T.Index → ℝ :=
  Sum.elim (fun i ↦ D f (T.arch.ξ i)) fun j ↦ D f ((T.finite j.1).ξ j.2)

def close (t : T.Rate) (H : ℝ) (f : ℤ[X]) : Prop :=
  ∀ i, T.distance f i ≤ H ^ (-t i)

/-- Polynomials to be counted, with or without the Galois condition. -/
def counted (F : Family) (t : T.Rate) (gal : Bool) (H : ℝ) : Set ℤ[X] :=
  {f | f ∈ F.family ∧ f.supNorm ≤ H ∧
    (f.map (algebraMap ℤ ℝ)).Splits ∧ (gal = true → symmetric f) ∧ T.close t H f}

def b (t : T.Rate) : ℝ := ∑ i, t i
def bArch (t : T.Rate) : ℝ := ∑ i, t (.inl i)

end System

/-! ## Main term -/

def ell (p : Nat.Primes) (t H : ℝ) : ℤ :=
  ⌈t * Real.logb (p : ℕ) H⌉

def radius (p : Nat.Primes) (t H : ℝ) : ℝ :=
  ((p : ℕ) : ℝ) ^ (-ell p t H)

/-- Height-dependent factor in the main term. -/
def System.M (T : System S) (F : Family) (t : T.Rate) (H : ℝ) : ℝ :=
  H ^ ((F.n : ℝ) - T.bArch t) * ∏ p : S, ∏ i, radius p (t (.inr ⟨p, i⟩)) H

def eulerFactor (F : Family) (S : Finset Nat.Primes) : ℝ :=
  if F.monic then 1 else ∏' q : {p : Nat.Primes // p ∉ S},
    (1 - (((q.val : ℕ) : ℝ) ^ F.n)⁻¹)

section Haar
variable (p : ℕ) [Fact p.Prime]

scoped instance : MeasurableSpace ℚ_[p] := borel _
scoped instance : BorelSpace ℚ_[p] := ⟨rfl⟩

def integersCompact : TopologicalSpace.PositiveCompacts ℚ_[p] :=
  ⟨⟨Metric.closedBall 0 1, isCompact_closedBall _ _⟩,
    0, mem_interior_iff_mem_nhds.mpr <| Metric.closedBall_mem_nhds _ one_pos⟩

/-- Additive Haar measure normalized on ℤ_p. -/
scoped instance : MeasureSpace ℚ_[p] := ⟨Measure.addHaarMeasure (integersCompact p)⟩

end Haar

/-- Choice of the `B_v` coordinate system. Allows evaluation rows scaled by
arbitrary nonzero `a_i`; in particular by 1 or by the paper's `a_{pi} = p^{d e_{pi}}`. -/
structure Chart {K : Type} [NormedField K] (F : Family) (T : Targets K) where
  a : Fin T.k → K
  nz : ∀ i, a i ≠ 0
  l : ℕ
  coord : Fin l → Fin F.n
  B : (Fin F.n → K) ≃ₗ[K] (Fin T.k → K) × (Fin l → K)
  fst : ∀ x i, (B x).1 i = a i * (F.Q x).eval (T.ξ i)
  snd : ∀ x i, (B x).2 i = x (coord i)
  /-- Row ordering. -/
  rows : Fin T.k ⊕ Fin l ≃ Fin F.n

namespace Chart

variable {F : Family}

section
variable {K : Type} [NormedField K] {T : Targets K} (c : Chart F T)

abbrev Pair := (Fin T.k → K) × (Fin c.l → K)

def matrix : Matrix (Fin F.n) (Fin F.n) K :=
  Matrix.of fun i j ↦
    let v := c.B (Pi.single j 1)
    Sum.elim v.1 v.2 (c.rows.symm i)

def det : K := c.matrix.det

def A (f : K[X]) (i : Fin T.k) : K := c.a i * f.eval (T.ξ i)

/-- Polynomial with evaluation rows zero, remaining coordinates y,
fixed coefficients scaled by s.
Take s = 0 at infinity for the paper's F_y, s = 1 at p for P_z. -/
def slice (s : K) (y : Fin c.l → K) : K[X] :=
  s • F.base + F.Q (c.B.symm (-(s • c.A F.base), y))

def g (s : K) (y : Fin c.l → K) : Fin T.k → K :=
  c.A (derivative (c.slice s y))

def region (s : K) (shape : K[X] → Prop) : Set c.Pair :=
  {v | shape (c.slice s v.2) ∧ ∀ i, ‖v.1 i‖ ≤ ‖c.g s v.2 i‖}

end

def realShape (F : Family) (f : ℝ[X]) : Prop :=
  f.supNorm ≤ 1 ∧ f.degree = F.hi ∧
    (F.monic = false → 0 < f.leadingCoeff) ∧ f.Splits ∧ f.Separable

def realRegion {T : Targets ℝ} (c : Chart F T) : Set c.Pair :=
  c.region 0 (realShape F)

/-- C_∞. -/
def realDensity {T : Targets ℝ} (c : Chart F T) : ℝ :=
  ‖c.det‖⁻¹ * volume.real c.realRegion

variable {p : ℕ} [Fact p.Prime] {T : Targets ℚ_[p]}

/-- C_p. supNorm 1 means integral with a unit coefficient (the latter
automatic in the monic families). -/
def finiteDensity (c : Chart F T) : ℝ :=
  ‖c.det‖⁻¹ * ∫ y in {y | ‖y‖ ≤ 1 ∧ (c.slice 1 y).supNorm = 1},
    ∏ i, ‖c.g 1 y i‖

end Chart

structure Charts (F : Family) (T : System S) where
  arch : Chart F T.arch
  finite : ∀ p, Chart F (T.finite p)

/-- C. -/
def Charts.density {F : Family} {T : System S} (c : Charts F T) : ℝ :=
  c.arch.realDensity * (∏ p, (c.finite p).finiteDensity) * eulerFactor F S

/-! ## Conclusions -/

namespace System

/-- Conclusions of the count theorem.
Local charts exist with any specified nonzero scalings by `LocalInputs`. -/
structure Conclusion (T : System S) (F : Family) : Prop where
  obstruction : ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∀ f, F.Member f →
      c * f.supNorm ^ (-(F.n : ℝ) - ε) ≤ ∏ i, T.distance f i
  none : ∀ (t : T.Rate), (∀ i, 0 < t i) → (F.n : ℝ) < T.b t →
    ∀ᶠ H in atTop, ∀ f, F.Member f → f.supNorm ≤ H → ¬ T.close t H f
  finite (t : T.Rate) (gal : Bool) (H : ℝ) : (T.counted F t gal H).Finite
  charts : Nonempty (Charts F T)
  positive (c : Charts F T) : 0 < c.density
  order (t : T.Rate) : T.M F t =Θ[atTop] (fun H : ℝ ↦ H ^ ((F.n : ℝ) - T.b t))
  asymptotic (t : T.Rate) (ht : ∀ i, 0 < t i) (hb : T.b t < (F.n : ℝ))
      (c : Charts F T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H in atTop, ∀ gal : Bool,
      |((T.counted F t gal H).ncard : ℝ) - c.density * T.M F t H| ≤
        H ^ (-δ) * T.M F t H

end System

def powerTargets {K : Type} [Field K] (d k : ℕ) (θ : K) : Targets K :=
  ⟨k, fun i ↦ θ ^ ((d+1) ^ (i : ℕ))⟩

/-- Availability and properties of local inputs.
Also the example in the final remark. -/
structure LocalInputs : Prop where
  charts {K : Type} [NormedField K] [CharZero K] (F : Family) (T : Targets K)
      (hk : T.k ≤ F.n) (hs : T.Spark F.d)
      (a : Fin T.k → K) (ha : ∀ i, a i ≠ 0) :
    ∃ c : Chart F T, c.a = a
  spark {K : Type} [Field K] [CharZero K] (d : ℕ) (T : Targets K)
      (h : AlgebraicIndependent ℚ T.ξ) : T.Spark d
  distinct {K : Type} [Field K] [CharZero K] (d : ℕ) (hd : 0 < d)
      (T : Targets K) (hs : T.Spark d) :
    Function.Injective T.ξ ∧ ∀ i, T.ξ i ≠ 0
  powers {K : Type} [Field K] [CharZero K] (d k : ℕ) (θ : K) (h : Transcendental ℚ θ) :
    (powerTargets d k θ).Spark d
  witness {p : ℕ} [Fact p.Prime] (F : Family) (T : Targets ℚ_[p])
      (hk : T.k ≤ min F.n F.d) (h : AlgebraicIndependent ℚ T.ξ) (hv : T.ValOK F) :
    T.Witness F
  powersWitness {p : ℕ} [Fact p.Prime] (F : Family) (k : ℕ)
      (hk : k ≤ min F.n F.d) (θ : ℚ_[p]) (h : Transcendental ℚ θ)
      (hv : (powerTargets F.d k θ).ValOK F) :
    (powerTargets F.d k θ).Witness F
  necessary {p : ℕ} [Fact p.Prime] (F : Family) (T : Targets ℚ_[p])
      (h : Function.Injective T.ξ)
      (happrox : ∀ ε : ℝ, 0 < ε → ∃ f, F.Member f ∧ ∀ i, D f (T.ξ i) < ε) :
    T.ValOK F
  real (F : Family) (T : Targets ℝ) (hk : T.k < F.n) (hs : T.Spark F.d) (c : Chart F T) :
    MeasurableSet c.realRegion ∧ Bornology.IsBounded c.realRegion ∧ 0 < c.realDensity
  finite {p : ℕ} [Fact p.Prime] (F : Family) (T : Targets ℚ_[p])
      (hw : T.Witness F) (c : Chart F T) : 0 < c.finiteDensity
  haar {p : ℕ} [Fact p.Prime] :
    Measure.IsAddHaarMeasure (volume : Measure ℚ_[p]) ∧ volume {x : ℚ_[p] | ‖x‖ ≤ 1} = 1
  euler (F : Family) (S : Finset Nat.Primes) (h : F.monic = false) :
    HasProd (fun q : {p : Nat.Primes // p ∉ S} ↦
      1 - (((q.val : ℕ) : ℝ) ^ F.n)⁻¹) (eulerFactor F S) ∧
      0 < eulerFactor F S

def Targets.rootPoly {K : Type} [Field K] (T : Targets K) : K[X] :=
  ∏ i, (X - C (T.ξ i))

def Targets.V (T : Targets ℝ) : ℝ :=
  ∏ j, ∏ i ∈ Finset.Iio j, |T.ξ j - T.ξ i|

/-- The explicit monic volume in the saturated case (`eq:monic-volume`).
Use the complementary coordinate reading off the coefficient of X^k. -/
def MonicVolume : Prop :=
  ∀ T : Targets ℝ, Function.Injective T.ξ →
    ∃ c : Chart (Family.monicFree (T.k+1) (Nat.succ_pos _)) T,
      c.a = 1 ∧ c.l = 1 ∧ (∀ j, (c.coord j).val = T.k) ∧
      |c.det| = T.V ∧
      (∀ y : ℝ, c.slice 0 (fun _ ↦ y) = y • T.rootPoly) ∧
      (∏ i, |(derivative T.rootPoly).eval (T.ξ i)|) = T.V ^ 2 ∧
      c.realDensity =
        2 ^ (T.k+1) * T.V / ((T.k+1 : ℝ) * T.rootPoly.supNorm ^ (T.k+1))

end OAI.NumberTheory.Transcendence.CurvePeriods.Count
