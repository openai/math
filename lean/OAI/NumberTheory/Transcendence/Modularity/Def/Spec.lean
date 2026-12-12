module

public import OAI.NumberTheory.Transcendence.Modularity.Tester
public import OAI.NumberTheory.Transcendence.Modularity.Galois.Basic
public import OAI.NumberTheory.Transcendence.Modularity.CNL.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def

open Arith Local Filter Matrix IsLocalRing

variable {p q : Nat.Primes} (ρ : Res p) (F : CoeffField p)

/-- The gap evaluated at a local representation. -/
def localGap {A : Type*} [CommRing A] (r : GR (GQp q) A) : A :=
  q.val * (r.tr (Frob q)) ^ 2 * ((r.det (Frob q))⁻¹).val - (q.val + 1 : A)^2

lemma localGap_loc {A : Type*} [CommRing A] (r : GR GQ A) (q) :
    localGap (r.loc q) = r.gap q := rfl

/-- A component chart; no equations required for its matrix tuple. -/
structure Chart (q : Nat.Primes) where
  R : CNL (integers F)
  abs : R.AbsDomain
  mat : GQp q → GL (Fin 2) R

variable {F} in
def Chart.Admits (c : Chart F q) {A : Type} [CommRing A] [Algebra (integers F) A]
    (r : GR (GQp q) A) : Prop :=
  ∃ φ : c.R →ₐ[integers F] A, ∀ g, GeneralLinearGroup.map φ.toRingHom (c.mat g) = r g

variable {F} in
structure Chart.Tame (c : Chart F q) (P : GR (GQp q) (OBar p) → Prop) : Prop where
  dim : ringKrullDim c.R ≤ 5
  dense : Dense (Algebra.adjoin (integers F)
    (Set.range fun a : GQp q × Fin 2 × Fin 2 => c.mat a.1 a.2.1 a.2.2) : Set c.R)
  admits (r : GR (GQp q) (OBar p)) (y : GL (Fin 2) (OBar p)) (χ : GQp q →* (OBar p)ˣ) :
    Continuous r → r.reduceBar = ρ.toBar.loc q → P r →
    GeneralLinearGroup.map (residue _) y = 1 →
    Continuous χ → (∀ g ∈ inertia q, χ g = 1) → (∀ g, residue _ (χ g).val = 1) →
    ((r.change y).twist χ).reduceBar = ρ.toBar.loc q →
    c.Admits ((r.change y).twist χ)

/-- Tame input: one component covers the local predicate up to strict
change of frame and strict unramified twist. -/
def GoodAt (q : Nat.Primes) (P : GR (GQp q) (OBar p) → Prop) : Prop :=
  ∀ᶠ F in largeCoeff p, ∃ c : Chart F q, c.Tame ρ P

variable {F} in
structure Chart.Wild (c : Chart F p) : Prop where
  dim : ringKrullDim c.R ≤ if p.val = 2 then 8 else 9
  admits (A : CNL (integers F)) (h : A.Strict) (r : GR (GQp p) A) :
    Continuous r →
    r.map h.aug.toRingHom = (ρ.loc p).map (algebraMap _ (res F)) →
    (p.val = 2 → r.det (Frob p) = 1 ∧ r.det (art p (-1)) = -1) →
    c.Admits r

/-- Wild local theorem at p allowing all ramification (in p=2,
fixing two determinant values). -/
def WildBound : Prop :=
  ∀ (p : Nat.Primes) (ρ : Res p), ρ.Good →
    ∀ᶠ F in largeCoeff p, ∃ c : Chart F p, c.Wild ρ

variable (S Q : Finset Nat.Primes) (P : (q : Nat.Primes) → GR (GQp q) (OBar p) → Prop)

/-- Breuil–Mézard style gap input. -/
def GapWitness (q : Nat.Primes) : Prop :=
  ∀ c : ℝ, c < 1 → ∃ r : GR (GQp q) (OBar p),
    Continuous r ∧ r.reduceBar = ρ.toBar.loc q ∧ P q r ∧ c < ‖localGap r‖

/-- Global point at auxiliary prime set Q. -/
structure Point (r : GR GQ (OBar p)) : Prop where
  continuous : Continuous r
  reduce : r.reduceBar = ρ.toBar
  unram (q : Nat.Primes) : q ∉ S → q ∉ Q → (r.loc q).Unram
  tame (q : Nat.Primes) : q ∈ S → q ≠ p → P q (r.loc q)
  tameDet : p.val = 2 → ∀ q ∈ S, q ≠ p → ∀ g ∈ inertia q, (r.loc q).det g = 1
  auxDet : p.val = 2 → ∀ q ∈ Q, (r.loc q).det (art q (-1)) = 1
  odd : r.det conjQ = -1

variable {F} in
/-- The ring handles every family of points. -/
def Handles (R : CNL (integers F)) (gap : Nat.Primes → R) (b : ℕ) : Prop :=
  ∀ (I : Type) [Finite I] [Nonempty I] (r : I → GR GQ (OBar p)),
    (∀ i, Point ρ S Q P (r i)) →
    ∃ φ : R →ₐ[integers F] MvPowerSeries (Fin b) (tester (integers F) r),
      Function.Surjective φ ∧
      ∀ q ∈ S, q ≠ p → φ (gap q) = MvPowerSeries.C (tester.gap (integers F) r q)

structure Chosen (m d C : ℕ) (X : Option (GR GQ (OBar p)))
    {I : Type} (r : I → GR GQ (OBar p)) : Prop where
  card : Q.card = m
  disjoint : Disjoint Q S
  modEq : ∀ q ∈ Q, q.val ≡ 1 [MOD p.val ^ d]
  large : ∀ q ∈ Q, d < q.val
  nonzero : p.val ≠ 2 → ∀ q ∈ Q, ρ.gap q ≠ 0
  target : ∀ x ∈ X, ∀ q ∈ Q, 1 ≤ ‖x.gap q‖ * (p.val : ℝ) ^ C
  many : ∃ s : Finset I, Nat.card I ≤ C * s.card ∧
    ∀ i ∈ s, ∀ q ∈ Q, 1 ≤ ‖(r i).gap q‖ * (p.val : ℝ) ^ C

/-- Auxiliary primes can be chosen at all depths with the property W,
with control on the gaps. -/
def CanChoose (m : ℕ) (W : Finset Nat.Primes → Prop) : Prop :=
  ∀ X : Option (GR GQ (OBar p)),
    (∀ x ∈ X, Continuous x ∧ x.reduceBar = ρ.toBar) →
    ∃ C : ℕ, 0 < C ∧
      ∀ (d : ℕ) (I : Type) [Finite I] (r : I → GR GQ (OBar p)),
        (∀ i, Continuous (r i)) →
        (∀ i, (r i).reduceBar = ρ.toBar) →
        ∃ Q, Chosen ρ S Q m d C X r ∧ W Q

/-- One ring to handle all depths. -/
structure RingSystem where
  m : ℕ
  ten : 10 ≤ m
  b : ℕ
  R : CNL (integers F)
  strict : R.Strict
  domain : IsDomain R
  torsionFree : Module.IsTorsionFree (integers F) R
  dim : ringKrullDim R ≤ ((4 + 2 * m + b : ℕ) : WithBot ℕ∞)
  gap : Nat.Primes → R
  gap_pow : ∀ q ∈ S, q ≠ p → GapWitness ρ P q → ∀ n : ℕ,
    gap q ^ n ∉ (maximalIdeal (integers F)).map (algebraMap _ R)
  canChoose : CanChoose ρ S m (fun Q => Handles ρ S Q P R gap b)

/-- Existence theorem for ring systems. -/
def SystemExists : Prop :=
  ∀ (p : Nat.Primes) (ρ : Res p), ρ.Good →
    ∀ (S : Finset Nat.Primes) (P : (q : Nat.Primes) → GR (GQp q) (OBar p) → Prop),
      p ∈ S → (∀ q ∉ S, (ρ.loc q).Unram) → (∀ q ∈ S, q ≠ p → GoodAt ρ q (P q)) →
      ∀ᶠ F in largeCoeff p, Nonempty (RingSystem ρ F S P)

end OAI.NumberTheory.Transcendence.Modularity.Def
