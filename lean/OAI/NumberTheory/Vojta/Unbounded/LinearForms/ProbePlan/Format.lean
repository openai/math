module

public import OAI.NumberTheory.Transcendence.PolyAction.Defs
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Sigma

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

/-- `α` indexes coordinates within a basis, `β` bases, `γ` all forms;
`τ` indexes factors, `σ` variables. `E` is the pattern cap; we tie
the paper's parameter σ to it by σ=1/E. `k` is k_* (degree budget). -/
structure ProbePlan {α β γ : Type} (idx : β → α → γ)
    (τ σ : Type) [Fintype τ] (E k : ℕ) where
  mult : τ → γ → ℕ
  mult_le : ∀ e j, mult e j ≤ E
  len : τ → ℕ
  len_pos : ∀ e, 0 < len e
  budget : ∀ j, ∑ e, mult e j * len e ≤ k
  g : τ → MvPolynomial σ ℤ
  deg : ∀ e, (g e).totalDegree ≤ len e

namespace ProbePlan

variable {α β γ : Type} {idx : β → α → γ} {τ σ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k)

/-- Whole digit polynomial. -/
def a (j : γ) : MvPolynomial σ ℤ :=
  ∏ e, F.g e ^ F.mult e j

/-- Its value. -/
def val {R : Type*} [CommRing R] (z : σ → R) (j : γ) : R :=
  aeval z (F.a j)

lemma val_map {R S H : Type*} [CommRing R] [CommRing S]
    [FunLike H R S] [RingHomClass H R S] (f : H) (z : σ → R) (j : γ) :
    F.val (f ∘ z) j = f (F.val z j) :=
  (comp_aeval_apply z (f : R →+* S).toIntAlgHom (F.a j)).symm

variable [Fintype α]

/-- Weight of a pattern in this basis. -/
def mass (b : β) (e : τ) : ℕ :=
  ∑ i, F.mult e (idx b i)

/-- β in the paper. -/
def quota (T : ℕ) (b : β) (e : τ) : ℕ :=
  ⌊(T : ℝ) * (((F.mass b e : ℝ) - 1) / Fintype.card α - F.mass b e / (E : ℝ))⌋₊

/-- β' in the paper. -/
def quota' (T J : ℕ) (b : β) (e : τ) : ℕ :=
  F.quota T b e - 2 * J

/-- p_B in the paper. -/
def h (T J : ℕ) (b : β) : MvPolynomial σ ℤ :=
  ∏ e, F.g e ^ F.quota' T J b e

/-- Its degree budget. -/
def degH (T J : ℕ) (b : β) : ℕ :=
  ∑ e, F.quota' T J b e * F.len e

/-- Allowed multiplier degree. -/
def L (T J : ℕ) (b : β) : ℕ :=
  (k + 1) * T - F.degH T J b

/-- Probe row index. -/
abbrev Row (T J : ℕ) : Type := Σ b : β, Mon σ (F.L T J b)

variable [DecidableEq β] {R : Type*} [CommRing R]

/-- Probe. -/
def S (T J : ℕ) (z : σ → R) (b : β) :
    Matrix (F.Row T J) (Mon σ J) R :=
  .of fun i m =>
    if i.1 = b then coeff m.val (translate z
      (map (Int.castRingHom R) (F.h T J b) * monomial i.2.val 1))
    else 0

lemma S_apply (T J : ℕ) (z : σ → R) (b : β)
    (i : F.Row T J) (m : Mon σ J) :
    F.S T J z b i m =
      if i.1 = b then coeff m.val (translate z
        (map (Int.castRingHom R) (F.h T J b) * monomial i.2.val 1))
      else 0 := rfl

lemma S_map (T J : ℕ) {S' : Type*} [CommRing S'] (f : R →+* S')
    (z : σ → R) (b : β) :
    (F.S T J z b).map f = F.S T J (f ∘ z) b := by
  ext i m
  simp only [Matrix.map_apply, S_apply]
  split
  · rw [← coeff_map, map_translate, map_mul, map_monomial, map_one, map_map,
      show f.comp (Int.castRingHom R) = Int.castRingHom S' from Subsingleton.elim ..]
  · exact map_zero f

end ProbePlan

end OAI.NumberTheory.Vojta.Unbounded.LinearForms
