module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalAPI
public import OAI.NumberTheory.Transcendence.Modularity.Aut.GFinite
public import OAI.NumberTheory.Transcendence.Modularity.Euler

/-!
# Local Whittaker specifications
-/

@[expose] public section
noncomputable section

open Nat (Primes)
open Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Modularity.GLq

/-- Whittaker functional. -/
def IsWhitt {q} (π : Rep ℂ (GLq q)) (f : π →ₗ[ℂ] ℂ) : Prop :=
  ∀ x v, f (π.ρ (n q x) v) = ψ q x * f v

/-- Spherical Whittaker value on diag(y,1). Arithmetic normalization. -/
def sphW (q : Primes) (t d : ℂ) (y : ℚ_[q]ˣ) : ℂ :=
  if 0 ≤ ordq q y then eulerCoeff t d (ordq q y).toNat / (q : ℂ) ^ (ordq q y).toNat else 0

/-- Polynomial data for Whittaker recurrence (no condition if supercuspidal). -/
def RecData {q} (π : Rep.{0} ℂ (GLq q)) (t d : ℂ) : Prop :=
  ∀ α β, HasParam π α β → t = α (πq q) + β (πq q) ∧ d = α (πq q) * β (πq q)

/-- Pointwise recursion. -/
def Recurs {q : Primes} (t d : ℂ) (f : ℚ_[q]ˣ → ℂ) (y : ℚ_[q]ˣ) : Prop :=
  (q : ℂ)^2 * f (πq q ^ 2 * y) = t * q * f (πq q * y) - d * f y

class Whittaker : Prop where
  exists_functional {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π) :
    ∃ f, IsWhitt π f ∧ f ≠ 0
  unique {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      {f g} (hf : IsWhitt π f) (hn : f ≠ 0) (hg : IsWhitt π g) :
    ∃ c : ℂ, g = c • f
  kirillov {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      {f} (hf : IsWhitt π f) (hn : f ≠ 0) {v} (hv : v ≠ 0) :
    ∃ y, f (π.ρ (a q y) v) ≠ 0
  deplete (q) (m : ℕ) :
    ∃ n, ∀ (π : Rep.{0} ℂ (GLq q)), Generic π → π.Fixed (Kp q m) ≠ ⊥ →
      ∀ f, IsWhitt π f → f ≠ 0 →
      ∃ v ∈ π.Fixed (Kp q n), ∀ y,
        f (π.ρ (a q y) v) = if ordq q y = 0 then 1 else 0
  spherical {q} {π : Rep.{0} ℂ (GLq q)}
      {f} (hf : IsWhitt π f)
      {v} (hv : v ∈ π.Fixed (K q))
      {t s : ℂ} (ht : T π v = t • v) (hs : S π v = s • v)
      (y) : f (π.ρ (a q y) v) = f v * sphW q t (q * s) y
  spherical_ne {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      {f} (hf : IsWhitt π f) (hn : f ≠ 0)
      {v} (hv : v ∈ π.Fixed (K q)) (hne : v ≠ 0) : f v ≠ 0
  ps_spherical {q} (α β : X q)
      {f} (hf : IsWhitt (PS α β) f)
      {v} (hv : v ∈ (PS α β).Fixed (K q)) (y) :
    f ((PS α β).ρ (a q y) v) =
      f v * sphW q (Satake α β) (α (πq q) * β (πq q)) y
  recurs (q) (m : ℕ) :
    ∃ D : ℕ, ∀ (π : Rep.{0} ℂ (GLq q)), Generic π →
      ∀ t d, RecData π t d →
      ∀ f, IsWhitt π f →
      ∀ v ∈ π.Fixed (Kp q m), ∀ y, (D : ℤ) ≤ ordq q y →
        Recurs t d (fun x => f (π.ρ (a q x) v)) y
  recurs_dia {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
      {t d} (hc : RecData π t d) {f} (hf : IsWhitt π f)
      (η θ : XT q) {v}
      (hv : ∀ g : I q, π.ρ g v = dia q η θ g • v)
      (y) (hy : 0 ≤ ordq q y) :
    Recurs t d (fun x => f (π.ρ (a q x) v)) y

end OAI.NumberTheory.Transcendence.Modularity.GLq
