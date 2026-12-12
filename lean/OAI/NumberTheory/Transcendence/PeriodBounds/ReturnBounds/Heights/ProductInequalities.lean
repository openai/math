module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.PolynomialNorms
public import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.Sampling

/-!
# Mahler and Gel'fond inequalities; factors

This builds on the proof of the return bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights

open Filter MvPolynomial Real MahlerSampling

variable {σ : Type}

def NearMul [Fintype σ] (N : MvPolynomial σ ℂ → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (f : ι → MvPolynomial σ ℂ) (P), P ≠ 0 → P = ∏ i, f i →
    |log (N P) - ∑ i, log (N (f i))| ≤ 4 * Fintype.card σ * P.totalDegree

structure ProductSpec (σ : Type) [Fintype σ] : Prop where
  last (P : MvPolynomial (Unit ⊕ σ) ℂ) (m : Unit →₀ ℕ) :
    let Q := (sumAlgEquiv ℂ Unit σ P).coeff m
    Q ≠ 0 → arch Q ≤ arch P + P.totalDegree * log 2
  all_coeff (P : MvPolynomial σ ℂ) :
    coeffMax P ≤ 2 ^ (P.totalDegree * Fintype.card σ) * exp (arch P)
  sandwich (P : MvPolynomial σ ℂ) (h : P ≠ 0) :
    |log (coeffMax P) - arch P| ≤ 2 * Fintype.card σ * P.totalDegree ∧
    |log (peak 0 1 P) - arch P| ≤ 2 * Fintype.card σ * P.totalDegree
  near_coeff : NearMul (σ := σ) coeffMax
  near_peak (a : σ → ℂ) (r : σ → ℝ) (hr : ∀ i, 0 < r i) : NearMul (peak a r)
  integer {ι : Type} [Fintype ι] (c : ℤ) (f : ι → MvPolynomial σ ℤ)
      (P : MvPolynomial σ ℤ) (h : P ≠ 0) (e : P = C c * ∏ i, f i) :
    log ‖c‖ + ∑ i, log (coeffMax (f i)) ≤
      log (coeffMax P) + 4 * Fintype.card σ * P.totalDegree

def Products : Prop :=
  ∀ (σ : Type) [Fintype σ], ProductSpec σ

structure Split (P : MvPolynomial σ ℤ) where
  ι : Type
  [fin : Fintype ι]
  f : ι → MvPolynomial σ ℤ
  prim (i : ι) : Primitive (f i)
  irr (i : ι) : Irreducible (f i)
  c : ℤ
  eq : P = C c * ∏ i, f i

attribute [instance] Split.fin

def degT (Q : MvPolynomial (Option σ) ℤ) :=
  (optionEquivLeft ℤ σ Q).natDegree

def Strike (F : Type) [NormedField F] (sep : ∀ {σ : Type}, Stage → (σ → F) → Prop) : Prop :=
  ∀ {σ : Type} [Fintype σ] (s : Stage) (a : σ → F) (_ha : sep s a) (z : F),
  let b := fun j => Option.elim j z a
  -- Any successful replacement will eventually have positive T-degree
  (∀ {Q}, Haze s b Q → ∀ᶠ n in atTop, 0 < degT (Q n)) ∧
  -- Choosing one of the primitive irreducibles
  (∀ {P}, Haze s b P → ∀ t : (n : ℕ) → Split (P n),
    ∃ Q, Haze s b Q ∧ ∀ᶠ n in atTop, Q n ∈ Set.range (t n).f)

structure Replace : Prop where
  primitive {σ : Type} {P : MvPolynomial (Option σ) ℤ}
    (h : Irreducible P) (h' : 0 < degT P) : Primitive P
  split {σ : Type} {P : MvPolynomial σ ℤ} (h : P ≠ 0) : Nonempty (Split P)
  count {σ : Type} {P : MvPolynomial σ ℤ} (h : P ≠ 0) (t : Split P) :
    t.c ≠ 0 ∧ Fintype.card t.ι ≤ P.totalDegree ∧ ∀ i, t.f i ∣ P
  low {σ : Type} [Fintype σ] (s : Stage) (P : ℕ → MvPolynomial σ ℤ)
    (hz : ∀ n, P n ≠ 0) (hl : s.Little (fun n => weight (P n))) :
    ∃ u : ℕ → ℝ, s.Little u ∧ ∀ n, ∀ Q, Q ∣ P n → weight Q ≤ u n
  arch : Strike ℂ Crisp
  padic (p : ℕ) [Fact p.Prime] : Strike ℂ_[p] Avoids

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights
