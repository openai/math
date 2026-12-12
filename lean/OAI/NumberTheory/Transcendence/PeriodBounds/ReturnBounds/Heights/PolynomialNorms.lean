module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.ScaleDichotomy
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Data.Finsupp.Weight

/-!
# Polynomial norms on polydisks

`Disks` covers supremum conventions, including the Gauss
description in *p-adic Schanuel*.

`Polydisk` gives the polynomial bounds, literal log-sup
form. For an arbitrary tuple with eventual separation
(*Arithmetic estimates*) or with the avoidance property (*p-adic Schanuel*).

This builds on the proof of the return bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights

open Filter Metric MvPolynomial Real

section

variable {σ F : Type} [NormedField F]

def room (a : σ → F) (r : σ → ℝ) := Set.univ.pi (fun i => ball (a i) (r i))
def roomClosed (a : σ → F) (r : σ → ℝ) := Set.univ.pi (fun i => closedBall (a i) (r i))

def readings (P : MvPolynomial σ F) (S : Set (σ → F)) := (fun z => ‖eval z P‖) '' S

def peak (a : σ → F) (r : σ → ℝ) (P : MvPolynomial σ F) : ℝ :=
  sSup (readings P (roomClosed a r))

structure PeakSpec (a : σ → F) (r : σ → ℝ) : Prop where
  pos (P : MvPolynomial σ F) : P ≠ 0 → 0 < peak a r P
  lub_open (P) : IsLUB (readings P (room a r)) (peak a r P)
  lub_closed (P) : IsLUB (readings P (roomClosed a r)) (peak a r P)

def centered (a : σ → F) (P : MvPolynomial σ F) : MvPolynomial σ F :=
  aeval (fun i => C (a i) + X i) P

def weighted (a : σ → F) (r : ℝ) (P : MvPolynomial σ F) (m : σ →₀ ℕ) :=
  ‖(centered a P).coeff m‖ * r ^ m.degree

def berkovichPolydisk (a : σ → F) (r : ℝ) : Set (MulRingSeminorm (MvPolynomial σ F)) :=
  {v | IsNonarchimedean v ∧ (∀ c, v (C c) = ‖c‖) ∧ ∀ i, v (X i - C (a i)) ≤ r}

structure GaussSpec (a : σ → F) (r : ℝ) : Prop where
  max_weighted (P) :
    IsGreatest (Set.range (weighted a r P)) (peak a (fun _ => r) P)
  berko (P : MvPolynomial σ F) :
    IsLUB ((fun v : MulRingSeminorm (MvPolynomial σ F) => v P) '' berkovichPolydisk a r)
      (peak a (fun _ => r) P)
  ultra : IsNonarchimedean (peak a (fun _ => r))
  const (c) : peak a (fun _ => r) (C c) = ‖c‖
  mul (P Q) : peak a (fun _ => r) (P * Q) =
    peak a (fun _ => r) P * peak a (fun _ => r) Q

end

structure Disks : Prop where
  arch {σ : Type} [Fintype σ] (a : σ → ℂ) (r : σ → ℝ) (hr : ∀ i, 0 < r i) :
    PeakSpec a r
  cauchy {σ : Type} [Fintype σ] (a : σ → ℂ) (r : ℝ) (hr : 0 < r)
      (P : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    weighted a r P m ≤ peak a (fun _ => r) P
  padic {σ : Type} [Fintype σ] (p : ℕ) [Fact p.Prime]
      (a : σ → ℂ_[p]) (r : ℝ) (hr : 0 < r) :
    PeakSpec a (fun _ => r) ∧ GaussSpec a r

/-- No polynomials satisfying both inequalities. -/
def Excludes {σ F : Type} [NormedField F] (a : σ → F) (ξ K : ℝ) : Prop :=
  ¬ ∃ (D : ℕ) (P : MvPolynomial σ ℤ),
    1 ≤ D ∧ P ≠ 0 ∧ P.totalDegree ≤ D ∧
      log (coeffMax P) ≤ D * K ^ ξ ∧
      log (peak a (fun _ => exp (-(2 * K))) (MvPolynomial.map (algebraMap ℤ F) P)) ≤
        -(D * K ^ (1 - ξ))

def BoundIff (F : Type) [NormedField F] : Prop :=
  ∀ {σ : Type} [Fintype σ] (a : σ → F) (ξ K : ℝ), BallBound a ξ K ↔ Excludes a ξ K

structure Polydisk : Prop where
  arch {σ : Type} [Fintype σ] (s : Stage) (a : σ → ℂ) (ha : Crisp s a) :
    ∃ ξ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n in atTop, Excludes a ξ (s.k n)
  padic {σ : Type} [Fintype σ] (p : ℕ) [Fact p.Prime]
      (s : Stage) (a : σ → ℂ_[p]) (ha : Avoids s a) :
    ∃ ξ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n in atTop, Excludes a ξ (s.k n)
  equiv_arch : BoundIff ℂ
  equiv_padic (p : ℕ) [Fact p.Prime] : BoundIff ℂ_[p]

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights
