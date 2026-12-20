module

public import OAI.NumberTheory.ShaAV.SF.Base
public import OAI.NumberTheory.ShaAV.SF.Grid
public import OAI.NumberTheory.ShaFiniteness.Green.Amb
public import OAI.NumberTheory.RankCircuits.Place.Frobenius
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits
open scoped BigOperators

namespace ParamV
variable (u : ParamV)

/-- The number of ordinary terms allowed; pad switches to this many. -/
def cap : ℕ := pow2Aux ((100 * A) * u.big.t)

lemma cap_dyadic : u.cap = 2 ^ ((100 * A) * u.big.t) := (pow2Aux _).2

@[money_add cap] lemma cap_real : (u.cap : ℝ) = u.P ^ A := by
  rw [cap_dyadic, P, Param.P, ← pow_mul, Param.X, Param.r_eq, Nat.cast_pow, Nat.cast_pow, ← pow_mul, Nat.mul_comm]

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
  | some _ => 1 / u.P ^ 100000000

lemma dF_dvd : u.dF ∣ u.D := by
  rw [dF, u.D_eq]
  exact pow_dvd_pow _ (by unfold stride; money)

lemma lvl_dvd (i : u.Index) : u.lvl i ∣ u.D := by
  cases i
  · exact u.dF_dvd
  · exact dvd_rfl

end ParamV

abbrev ParamV.Grid (u : ParamV) := GridV u.dim

/-- Common arithmetic data for the model construction, and for all
switches over the model. -/
structure ArenaV (u : ParamV) (K : Amb) [NumberField K] [IsGalois ℚ K] where
  p : Nat.Primes
  p_large : u.P ≤ Real.log p.val
  p_small : Real.log p.val ≤ 2 * u.P
  unram : Unram K p
  imag : ∃ i : K, i ^ 2 = -1
  theta : K
  theta_unit : ∀ q (v : FinEmb K q), ‖v theta‖ = 1
  theta_arch : ∀ v : Arch K, ‖v theta‖ ≤ Real.exp 1
  exc : Finset Nat.Primes
  exc_cost : (∑ q ∈ exc, diffLog K q) ≤ u.L ^ 2
  iso : u.Γ ≃+ u.Grid u.D
  lens : Arch K → Xtor u.dim ≃+ Xtor u.dim
  active : Finset Gal(K/ℚ)
  active_many : (Nat.card Gal(K/ℚ) : ℝ) ≤ u.Y * (active.card : ℝ)
  active_inertia : ∀ q ∉ exc, ∀ (w : FinEmb K q) (σ τ : Gal(K/ℚ)),
    IsInertia w (σ * τ⁻¹) → (σ ∈ active ↔ τ ∈ active)
  /-- Permutations used to transport offsets along branches; the action
  on inactive branches doesn't matter (just set it to the identity). -/
  action : Gal(K/ℚ) → (u.Γ ≃+ u.Γ)
  action_inertia : ∀ q ∉ exc, ∀ (w : FinEmb K q) (σ τ : Gal(K/ℚ)),
    IsInertia w (σ * τ⁻¹) → action σ = action τ
  Zone : Type
  [zero : Zero Zone]
  valid : (u.Index → Gal(K/ℚ) → Zone) → Prop
  /-- Can move from the given points to the given torsion centers locally,
  for this horizontal embedding and branch. -/
  hit : FinEmb K p → Gal(K/ℚ) → (u.Index → Zone) → (u.Index → u.Γ) → Prop

attribute [instance] ArenaV.zero

variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]

namespace ArenaV
variable (B : ArenaV u K)

/-- Gauge parameter on branch σ. -/
def h (σ : Gal(K/ℚ)) : K := σ⁻¹ B.theta

/-- Ramified prime not exceptional. -/
def Hot (q : Nat.Primes) : Prop := q ∉ B.exc ∧ ¬Unram K q

open Classical in
def Light (z : u.Index → Gal(K/ℚ) → B.Zone) : Prop :=
  ∀ s : Finset Nat.Primes, (∀ q ∈ s, B.Hot q) →
    (∑ q ∈ s, diffLog K q * 𝔼 w : FinEmb K q,
        if ∃ i σ τ, IsInertia w (σ * τ⁻¹) ∧ z i σ ≠ z i τ then (1:ℝ) else 0)
      ≤ u.P ^ Param.A

end ArenaV

/-- A switch, with marker coefficients. -/
structure SwitchV (B : ArenaV u K) (M : Type) where
  β : u.Index → M → ℤ
  β_bound : ∀ i m, |β i m| ≤ u.r
  z : u.Index → Gal(K/ℚ) → B.Zone
  z_off : ∀ i, ∀ σ ∉ B.active, z i σ = 0
  valid : B.valid z
  light : B.Light z

namespace SwitchV
variable {B : ArenaV u K} {M : Type} (S : SwitchV B M)

/-- Agreement on reduction of all arguments with torsion points. -/
def Hit (w : FinEmb K B.p) (σ : Gal(K/ℚ)) (t : u.Index → u.Γ) : Prop :=
  B.hit w σ (fun i => S.z i σ) t

/-- Branchwise hypothesis for shifting as requested. No hypothesis
needed on inactive branches. -/
def CanShift {T : Type*} (w : FinEmb K B.p) (σ : Gal(K/ℚ))
    (tag : M → T) (sh : M → u.Γ) : Prop :=
  σ ∈ B.active → ∃ t, S.Hit w σ t ∧ ∃ χ : T → u.Γ, ∀ m,
    sh m = B.action σ (-(∑ i, S.β i m • t i)) + χ (tag m)

end SwitchV
end OAI.NumberTheory.ShaFiniteness
