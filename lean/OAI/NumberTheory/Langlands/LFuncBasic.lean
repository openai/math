module

public import OAI.NumberTheory.Langlands.PlacesDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic

/-!
# Data prescribing a completed L-function

`EulerData K` is raw local data: finite-place roots, infinite-place shifts,
and a global conductor. We give it a commutative monoid structure for direct sums
(product of L-functions). This file also defines:

* `HasGrowth` and `Tempered`
* `coeff`, `primeTimeK`, `primeWeightK` for explicit formulae
* operations: conjugate, translate, omit factors

Meromorphic local factors are in `MerUnits.Local`, the L-function in `EulerData.LFuncDefs`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.NumberField
open scoped ComplexConjugate

/-- Euler data. At a finite place each root contributes `(1 - α q^(-s))⁻¹`.
At an infinite place each shift contributes `Γℝ(s+μ)`; complex gamma factors are
split into two such real gamma factors. The conductor is a positive real number,
including discriminant factors in the standard normalization. -/
@[ext] structure EulerData (K : Type) [Field K] [NumberField K] where
  roots : FinPlace K → Multiset ℂ
  arch : InfinitePlace K → Multiset ℂ
  conductor : ℝ
  conductor_pos : 0 < conductor

variable {K : Type} [Field K] [NumberField K]

namespace FinPlace
variable (v : FinPlace K)

/-- Logarithmic norm. -/
def logNorm : ℝ := Real.log v.q

lemma logNorm_pos : 0 < v.logNorm := Real.log_pos (by exact_mod_cast v.one_lt_q)

lemma exp_logNorm : Real.exp v.logNorm = v.q := Real.exp_log (by exact_mod_cast v.q_pos)

end FinPlace

/-- Time `n log q` of a prime power. -/
def primeTimeK (p : FinPlace K × ℕ+) : ℝ := (p.2 : ℕ) * p.1.logNorm

/-- Weight in the centered explicit formula. -/
def primeWeightK (p : FinPlace K × ℕ+) : ℝ :=
  p.1.logNorm * Real.exp (-primeTimeK p / 2)

namespace EulerData
variable (D E : EulerData K)

/-- All gamma shifts. -/
def shifts : Multiset ℂ := ∑ v, D.arch v

/-- Prime-power coefficient (without log or centering factors). -/
def coeff (p : FinPlace K × ℕ+) : ℂ :=
  ((D.roots p.1).map (· ^ (p.2 : ℕ))).sum

/-- Growth bound for convergence in `Re s > σ + 1`. -/
structure HasGrowth (σ : ℝ) : Prop where
  card_bdd : ∃ n : ℕ, ∀ v, (D.roots v).card ≤ n
  norm_le : ∀ v, ∀ α ∈ D.roots v, ‖α‖ ≤ (v.q : ℝ) ^ σ

/-- The bounds on local roots/shifts furnished by temperedness. -/
structure Tempered : Prop where
  growth : D.HasGrowth 0
  shifts_nonneg : ∀ μ ∈ D.shifts, 0 ≤ μ.re

instance : One (EulerData K) :=
  ⟨⟨fun _ ↦ 0, fun _ ↦ 0, 1, zero_lt_one⟩⟩

instance : Mul (EulerData K) where
  mul X Y :=
    ⟨fun v ↦ X.roots v + Y.roots v, fun v ↦ X.arch v + Y.arch v, X.conductor * Y.conductor,
      mul_pos X.conductor_pos Y.conductor_pos⟩

@[simp] lemma roots_one (v : FinPlace K) : (1 : EulerData K).roots v = 0 := rfl
@[simp] lemma arch_one (v : InfinitePlace K) : (1 : EulerData K).arch v = 0 := rfl
@[simp] lemma conductor_one : (1 : EulerData K).conductor = 1 := rfl

@[simp] lemma roots_mul (v) : (D * E).roots v = D.roots v + E.roots v := rfl
@[simp] lemma arch_mul (v) : (D * E).arch v = D.arch v + E.arch v := rfl
@[simp] lemma conductor_mul : (D * E).conductor = D.conductor * E.conductor := rfl

instance : CommMonoid (EulerData K) where
  one_mul X := by ext <;> simp
  mul_one X := by ext <;> simp
  mul_assoc X Y Z := by ext <;> simp [mul_assoc, add_assoc]
  mul_comm X Y := by ext <;> simp [mul_comm, add_comm]

/-- Conjugate local data. -/
def bar : EulerData K where
  roots v := (D.roots v).map conj
  arch v := (D.arch v).map conj
  conductor := D.conductor
  conductor_pos := D.conductor_pos

/-- Translate local factors by `s ↦ s+w`, without changing the conductor. -/
def translate (w : ℂ) : EulerData K where
  roots v := (D.roots v).map ((v.q : ℂ) ^ (-w) * ·)
  arch v := (D.arch v).map (w + ·)
  conductor := D.conductor
  conductor_pos := D.conductor_pos

open Classical in
/-- Omit the local factors at `S`, without changing the conductor. -/
def «omit» (S : Finset (FinPlace K)) : EulerData K :=
  { D with roots v := if v ∈ S then 0 else D.roots v }

end EulerData
end OAI.NumberTheory.Langlands
