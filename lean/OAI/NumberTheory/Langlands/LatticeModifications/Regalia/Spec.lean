module

public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Regalia
public import OAI.NumberTheory.Langlands.Euler.Core
public import Mathlib.Basic.Complex.Basic

/-!
# Normal symbols

We use relaxation depth as argument, opposite to order or yaw cost.
All differential readings here at zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Regalia

open MvPolynomial

variable {ι σ : Type} [Finite σ]
  (p : Regalia ι) (v : ι → σ → ℝ)

def op (x : σ → ℝ) : MvPolynomial σ ℂ :=
  Euler.dir (fun j => (x j : ℂ))

def form : MvPolynomial σ ℂ :=
  p.normal (fun i => op (v i)) 0

def patch (d : σ → ℝ) : MvPolynomial σ ℂ :=
  p.form v - p.normal (fun i => op (v i)) (op d)

def writer (f : MvPolynomial σ ℂ) : MvPolynomial σ ℂ →ₗ[ℂ] ℂ :=
  (aeval (0 : σ → ℂ)).toLinearMap.comp (Euler.diff f)

omit [Finite σ] in
lemma writer_apply (f g : MvPolynomial σ ℂ) :
    writer f g = eval 0 (Euler.diff f g) := by
  simp [writer]

def width := writer (p.form v)

def correction (d : σ → ℝ) := writer (p.patch v d)


end OAI.NumberTheory.Langlands.LatticeModifications.Regalia
