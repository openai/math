module

public import OAI.NumberTheory.ShaFiniteness.Base
public import OAI.NumberTheory.ShaFiniteness.Green.Base
public import OAI.NumberTheory.RankCircuits.Place.Frobenius
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
open scoped BigOperators

namespace Param
variable (u : Param)

/-- The number of ordinary terms allowed; pad switches to this many. -/
def cap : ℕ := pow2Aux ((100 * A) * u.t)

lemma cap_dyadic : u.cap = 2 ^ ((100 * A) * u.t) := (pow2Aux _).2

@[money_add cap] lemma cap_real : (u.cap : ℝ) = u.X ^ (100 * A) := by
  rw [cap_dyadic, X, r_eq, Nat.cast_pow, Nat.cast_pow, ← pow_mul, Nat.mul_comm]

/-- Index of terms in a switch; `none` is the Fekete term. -/
abbrev Index := Option (Fin u.cap)

/-- Fekete grid level. -/
@[money_unfold] def dF : ℕ := u.r ^ 5

lemma dF_dyadic : u.dF = 2 ^ (u.t * 5) := by rw [dF, r_eq, ← pow_mul]

instance : NeZero u.dF := ⟨by rw [dF]; exact pow_ne_zero _ (NeZero.ne _)⟩

/-- Grid level of each term. -/
def lvl : u.Index → ℕ
  | none => u.dF
  | some _ => u.D

instance (i : u.Index) : NeZero (u.lvl i) := by cases i <;> unfold lvl <;> infer_instance

/-- Height budget. -/
def allowance : u.Index → ℝ
  | none => u.X ^ 22
  | some _ => 1 / u.X ^ (50 * B)

end Param

/-- Common arithmetic data for all switches and square construction. -/
structure Arena (E : Geo) (u : Param) (K : Amb) [NumberField K] [IsGalois ℚ K] where
  p : Nat.Primes
  p_good : E.Good p
  p_large : u.P ≤ Real.log p.val
  p_small : Real.log p.val ≤ 2 * u.P
  unram : Unram K p
  imag : ∃ i : K, i ^ 2 = -1
  theta : K
  theta_unit : ∀ q (v : FinEmb K q), ‖v theta‖ = 1
  theta_arch : ∀ v : Arch K, ‖v theta‖ ≤ Real.exp 1
  exc : Finset Nat.Primes
  exc_good : ∀ q ∉ exc, E.Good q
  exc_cost : (∑ q ∈ exc, diffLog K q) ≤ u.L ^ 2
  grid_le : grid u.D ≤ Defined E K
  iso : u.Γ ≃+ Grid u.D
  b15 : Pt
  b15_mem : b15 ∈ Defined E K
  b15_order : addOrderOf b15 = 15
  /-- Permutations used to transport offsets along branches.
  In application given by Galois action in the chosen basis. -/
  action : Gal(K/ℚ) → (u.Γ ≃+ u.Γ)
  action_inertia : ∀ q ∉ exc, ∀ (w : FinEmb K q) (σ τ : Gal(K/ℚ)),
    IsInertia w (σ * τ⁻¹) → action σ = action τ

namespace Arena

variable {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
  (B : Arena E u K)

/-- Gauge parameter on branch σ. -/
def h (σ : Gal(K/ℚ)) : K := σ⁻¹ B.theta

/-- Ramified prime not exceptional. -/
def Hot (q : Nat.Primes) : Prop := q ∉ B.exc ∧ ¬Unram K q

/-- Uniform pole avoidance at the places where needed. -/
def Avoid (z : Pt) : Prop :=
  ∀ (q : Nat.Primes), q = B.p ∨ B.Hot q →
    ∀ (e : ℂ ≃+* Cp q) (k : ℕ), E.delta (.fin e) ((2^k : ℕ) • z) = 1

def Follows {q : Nat.Primes} (w : FinEmb K q) (τ : Gal(K/ℚ)) (z : Gal(K/ℚ) → Pt) : Prop :=
  ∃ (e : ℂ ≃+* Cp q) (_ : ∀ x : K, e x = w (τ x))
    (L : Amb) (_ : K ≤ L) (A : Pt) (_ : A ∈ Defined E L) (g : Gal(K/ℚ) → AutC),
    Fixes (g τ) L ∧
    (∀ σ : Gal(K/ℚ), IsInertia w (σ * τ⁻¹) → z σ - z τ = E.auto (g σ) A - A) ∧
    ∀ x ∈ L, ‖e x‖ ≤ 1 →
      ∃ f : Polynomial ℂ, (∀ i, ‖e (f.coeff i)‖ ≤ 1) ∧
        ∀ σ : Gal(K/ℚ), IsInertia w (σ * τ⁻¹) → f.eval (B.h σ : ℂ) = g σ x

open Classical in
/-- Involvement norm. -/
def Light (z : u.Index → Gal(K/ℚ) → Pt) : Prop :=
  ∀ s : Finset Nat.Primes, (∀ q ∈ s, B.Hot q) →
    (∑ q ∈ s, diffLog K q * 𝔼 w : FinEmb K q,
        if ∃ i σ τ, IsInertia w (σ * τ⁻¹) ∧ z i σ ≠ z i τ then (1:ℝ) else 0)
      ≤ u.P ^ Param.A

end Arena

variable {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]

/-- A switch, with marker coefficients. -/
structure Switch (B : Arena E u K) (M : Type) where
  β : u.Index → M → ℤ
  β_bound : ∀ i m, |β i m| ≤ u.r
  z : u.Index → Gal(K/ℚ) → Pt
  z_mem : ∀ i σ, z i σ ∈ Defined E K
  z_height : ∀ i σ, height E (z i σ) ≤ u.allowance i
  /-- Auxiliary pole. -/
  b : Pt
  b_mem : b ∈ Defined E K
  b_tors : IsOfFinAddOrder b
  avoid : B.Avoid b
  avoid_z : ∀ i σ, B.Avoid (b + u.lvl i • z i σ)
  light : B.Light z
  follows : ∀ (q : Nat.Primes), B.Hot q →
    ∀ (w : FinEmb K q) (τ : Gal(K/ℚ)) (i : u.Index),
      (∀ σ, IsInertia w (σ * τ⁻¹) → z i σ = z i τ) ∨
      B.Follows w τ (z i)

namespace Switch

variable {B : Arena E u K} {M : Type} (S : Switch B M)

/-- Agreement on reduction of all arguments with torsion points. -/
def Hit (w : FinEmb K B.p) (σ : Gal(K/ℚ)) (t : u.Index → u.Γ) : Prop :=
  ∃ e : ℂ ≃+* Cp B.p, (∀ x : K, e x = w (σ x)) ∧
    ∀ i, E.delta (.fin e) (S.z i σ - B.iso (t i)) < 1

/-- Branchwise hypothesis for shifting as requested. -/
def CanShift {T : Type*} (w : FinEmb K B.p) (σ : Gal(K/ℚ))
    (tag : M → T) (sh : M → u.Γ) : Prop :=
  ∃ t, S.Hit w σ t ∧ ∃ χ : T → u.Γ, ∀ m,
    sh m = B.action σ (-(∑ i, S.β i m • t i)) + χ (tag m)

end Switch

end OAI.NumberTheory.ShaFiniteness
