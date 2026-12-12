module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import OAI.NumberTheory.Transcendence.Modularity.EC.AV
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Theorem
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform
public import OAI.NumberTheory.Transcendence.MixedTate.Twists.Center

/-!
# Twist values

Comparator for cor:twists (paper 2). We use elliptic curves given by
Weierstrass equations over ℚ, any models. Everything includes arbitrary
bad reduction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Twists

open Modularity

abbrev geo (E : EC ℚ) := E.map (algebraMap ℚ qbar)

/-- E' is a quadratic twist of E by D. Written in terms of
Weierstrass isomorphisms: for some f : E' → E over qbar and
d = √D, we have σ(f)=f if σ(d)=d and σ(f)=-f otherwise.
-/
def Quadratic (E E' : EC ℚ) (D : ℤ) : Prop :=
  D ≠ 0 ∧ ∃ d : qbar, d^2 = D ∧ ∃ f : (geo E').Iso (geo E),
    ∀ σ : Gal(↥qbar/ℚ),
    (σ d = d → f.c.map σ.toRingHom = f.c) ∧
    (σ d ≠ d → f.c.map σ.toRingHom = (f.trans (geo E).negIso).c)

/-- L-series coefficients (Mathlib, via minimal models). -/
def coeff (E : EC ℚ) (n : ℕ) : ℂ :=
  E.LFunction n

/-- Associated normalized weight-two newform via equality
of L-series coefficients. -/
def Associated (E : EC ℚ) (f : Modular.Newform) : Prop :=
  f.eps = 1 ∧ f.a = coeff E

/-- Signs indexed by 0 (+) and 1 (-). -/
def sign (s : Fin 2) : ℤ := if s = 0 then 1 else -1

/-- Family L for a curve and sign. We allow also imprimitive characters
of any positive modulus and twists by any nonzero integers. -/
def values (E : EC ℚ) (s : Fin 2) : Set ℂ :=
  {z | ∃ f, Associated E f ∧
    ∃ m : ℕ, 0 < m ∧ ∃ χ : DirichletCharacter ℂ m,
    χ (-1) = sign s ∧ z = center (dirichlet f.a χ)} ∪
  {z | ∃ D : ℤ, D.sign = sign s ∧
    ∃ E', Quadratic E E' D ∧ z = center (coeff E')}

/-- **Paper 2, cor:twists**. -/
structure TwistTheorem : Prop where
  quadratic (E : EC ℚ) (D : ℤ) : D ≠ 0 → ∃ E', Quadratic E E' D
  unique {E E' E'' : EC ℚ} {D : ℤ} :
    Quadratic E E' D → Quadratic E E'' D → Nonempty (E'.Iso E'')
  associated (E : EC ℚ) : ∃! f, Associated E f
  has (E : EC ℚ) : HasContinuation (coeff E)
  has_dirichlet (f : Modular.Newform) {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    HasContinuation (dirichlet f.a χ)
  proportional {E : EC ℚ} {s : Fin 2} {x y : ℂ} :
    x ∈ values E s → y ∈ values E s → y ≠ 0 → x / y ∈ qbar
  independent {ι : Type} [Finite ι] (E : ι → EC ℚ)
    (nonCM : ∀ i, Elliptic.NonCM (geo (E i)).agp)
    (h : Pairwise fun i j => ¬ Elliptic.Isogenous (geo (E i)).agp (geo (E j)).agp)
    (S : Set (ι × Fin 2)) (x : S → ℂ) :
    (∀ i, x i ∈ values (E i.val.1) i.val.2) →
    (∀ i, x i ≠ 0) →
    AlgebraicIndependent Elliptic.Fsol x

end OAI.NumberTheory.Transcendence.MixedTate.Twists
