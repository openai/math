module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.Analysis.Analytic.Uniqueness

/-! # Central value convention for weight 2

We use the value at 1 of the entire continuation of the Dirichlet series;
record existence including absolute convergence in the half-plane Re > 3/2.
No completion, no shift.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Twists

def dirichlet (a : ℕ → ℂ) {m : ℕ} (χ : DirichletCharacter ℂ m) : ℕ → ℂ :=
  fun n => a n * χ n

lemma dirichlet_one (a : ℕ → ℂ) :
    dirichlet a (1 : DirichletCharacter ℂ 1) = a := by
  funext n
  rw [dirichlet, show (n : ZMod 1) = 1 from Subsingleton.elim .., map_one, mul_one]

def IsContinuation (a : ℕ → ℂ) (D : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ D Set.univ ∧ ∀ s : ℂ, 3/2 < s.re → LSeriesHasSum a s (D s)

def HasContinuation (a : ℕ → ℂ) : Prop :=
  ∃ D, IsContinuation a D

def continuation (a : ℕ → ℂ) : ℂ → ℂ :=
  Classical.epsilon (IsContinuation a)

/-- Central L value (used for coefficient sequences with `HasContinuation`). -/
def center (a : ℕ → ℂ) : ℂ :=
  continuation a 1

variable {a : ℕ → ℂ} {D D' : ℂ → ℂ}

lemma HasContinuation.spec (h : HasContinuation a) : IsContinuation a (continuation a) :=
  Classical.epsilon_spec h

lemma IsContinuation.unique (h : IsContinuation a D) (h' : IsContinuation a D') : D = D' := by
  refine h.1.eq_of_eventuallyEq h'.1 (z₀ := 2) ?_
  filter_upwards [(isOpen_lt (f := fun _ => 3/2) continuous_const Complex.continuous_re).mem_nhds
    (show 3/2 < (2:ℂ).re by norm_num)] with s hs
  rw [← (h.2 s hs).LSeries_eq, ← (h'.2 s hs).LSeries_eq]

lemma IsContinuation.center_eq (h : IsContinuation a D) : center a = D 1 :=
  congrFun (h.unique (HasContinuation.spec ⟨D,h⟩)).symm 1

variable {b : ℕ → ℂ}

lemma isContinuation_congr (h : ∀ n, 0 < n → a n = b n) :
    IsContinuation a = IsContinuation b := by
  unfold IsContinuation
  simp_rw [LSeriesHasSum_congr _ _ (fun {n} hn => h n (Nat.pos_of_ne_zero hn))]

lemma hasContinuation_congr (h : ∀ n, 0 < n → a n = b n) :
    HasContinuation a ↔ HasContinuation b := by
  rw [HasContinuation,HasContinuation,isContinuation_congr h]

lemma center_congr (h : ∀ n, 0 < n → a n = b n) :
    center a = center b := by
  unfold center continuation
  rw [isContinuation_congr h]

end OAI.NumberTheory.Transcendence.MixedTate.Twists
