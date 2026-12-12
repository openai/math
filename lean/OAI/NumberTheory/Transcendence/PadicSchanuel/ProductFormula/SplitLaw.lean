module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.ProductFormula
public import Mathlib.NumberTheory.Padics.Complex

/-!
# Product-formula laws with a distinguished prime

At a selected prime, the finite-place mean is written in terms of actual embeddings
into the completed algebraic closure of the p-adics. The remaining finite-place
mean is supported on places away from that prime. The underlying law comes from
`OAI.NumberTheory.Transcendence.Schanuel.Places.ProductFormula`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula
open OAI.NumberTheory.Transcendence.Schanuel
open Places

abbrev PadicAlgEquiv (p : ℕ) [Fact p.Prime] := ℂ ≃ₐ[ℚ] ℂ_[p]
abbrev AwayFinitePlace (p : ℕ) := {v : FinitePlace // v.abv p = 1}

variable {p : ℕ} [Fact p.Prime]

def finitePlaceOfPadicEquiv (σ : PadicAlgEquiv p) : FinitePlace where
  abv := (IsAbsoluteValue.toAbsoluteValue norm).comp
    (f := σ.toAlgHom.toRingHom) σ.injective
  nonarch x y := by
    change ‖σ (x + y)‖ ≤ max ‖σ x‖ ‖σ y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max ..
  nontriv := by
    obtain ⟨y,hy⟩ := NormedField.exists_one_lt_norm ℂ_[p]
    exact ⟨σ.symm y, show 1 < ‖σ (σ.symm y)‖ from by simpa⟩

def padicPlace (σ : PadicAlgEquiv p) : Place := .fin (finitePlaceOfPadicEquiv σ)
def awayPlace (v : AwayFinitePlace p) : Place := .fin v.val

abbrev PadicLogBounded : (PadicAlgEquiv p → ℝ) → Prop := LogBoundedOn padicPlace
abbrev AwayLogBounded : (AwayFinitePlace p → ℝ) → Prop := LogBoundedOn awayPlace

lemma padicPlace_log_p (σ : PadicAlgEquiv p) : (padicPlace σ).log p = -Real.log p := by
  change Real.log ‖σ p‖ = _
  rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  simp

omit [Fact p.Prime] in
lemma awayPlace_log_p (v : AwayFinitePlace p) : (awayPlace v).log p = 0 := by
  change Real.log (v.val.abv p) = _
  rw [v.property, Real.log_one]

structure Law (p : ℕ) [Fact p.Prime] where
  arch : (Arch → ℝ) →ₗ[ℝ] ℝ
  paid : (PadicAlgEquiv p → ℝ) →ₗ[ℝ] ℝ
  unpaid : (AwayFinitePlace p → ℝ) →ₗ[ℝ] ℝ
  arch_nonneg : ∀ {f}, ArchLogBounded f → (∀ σ, 0 ≤ f σ) → 0 ≤ arch f
  paid_nonneg : ∀ {f}, PadicLogBounded f → (∀ σ, 0 ≤ f σ) → 0 ≤ paid f
  unpaid_nonneg : ∀ {f}, AwayLogBounded f → (∀ v, 0 ≤ f v) → 0 ≤ unpaid f
  arch_one : arch (fun _ => 1) = 1
  prod (x : ℂ) :
    arch (fun σ => (Place.arch σ).log x) +
      (paid (fun σ => (padicPlace σ).log x) + unpaid (fun v => (awayPlace v).log x)) = 0

namespace Law
variable (μ : Law p)

def toLaw : Places.Law where
  arch := μ.arch
  fin := μ.paid.comp (LinearMap.funLeft ℝ ℝ finitePlaceOfPadicEquiv) + μ.unpaid.comp (LinearMap.funLeft ℝ ℝ Subtype.val)
  arch_nonneg := μ.arch_nonneg
  fin_nonneg := fun h nn => add_nonneg (μ.paid_nonneg (h.comp _) (fun _ => nn _))
    (μ.unpaid_nonneg (h.comp _) (fun _ => nn _))
  arch_one := μ.arch_one
  prod := μ.prod

abbrev h (x : ℂ) := μ.toLaw.h x

def mass (s : Set (PadicAlgEquiv p)) := μ.paid (s.indicator (fun _ => 1))

lemma arch_const (c : ℝ) : μ.arch (fun _ => c) = c := μ.toLaw.arch_const c

lemma paid_one : μ.paid (fun _ => 1) = 1 := by
  have pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hp (σ : Arch) : (Place.arch σ).log p = Real.log p := by
    change Real.log ‖σ p‖ = _
    rw [map_natCast, Complex.norm_natCast]
  have h := μ.prod p
  simp_rw [hp, padicPlace_log_p, awayPlace_log_p, mean_zero, arch_const] at h
  apply mul_left_cancel₀ pos.ne'
  rw [← mean_const_mul]
  simp only [mul_one]
  rw [mean_neg] at h
  linarith

end Law

/-- Flexibility allowing reselection preserving heights and finite-cylinder
masses at p. -/
def Adjustable (good : Law p → Prop) : Prop :=
  ∀ μ : Law p, ∃ ν : Law p, good ν ∧ ν.h = μ.h ∧
    ∀ (s : Set (PadicAlgEquiv p)) (t : Set ℂ), t.Finite →
      (∀ σ τ : PadicAlgEquiv p, (∀ x ∈ t, σ x = τ x) → σ ∈ s → τ ∈ s) →
      ν.mass s = μ.mass s

end OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula
