module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Generic prime counting interface, independent of number fields. The index type can be rational
primes, finite places, or a family with several labels per prime; `Size` holds just the norm.
Weights need not be positive or real. Endpoints for `theta` are inclusive.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.PNT
open Filter Real Set

/-- A locally finite indexing by integers ≥2. -/
structure Size (ι : Type) where
  q : ι → ℕ
  two_le : ∀ i, 2 ≤ q i
  finite : ∀ n : ℕ, {i | q i ≤ n}.Finite

variable {ι : Type}

namespace Size

variable (S : Size ι)

/-- Logarithmic time. -/
def L (i : ι) : ℝ := Real.log (S.q i)

lemma one_lt (i : ι) : 1 < (S.q i : ℝ) := by
  exact_mod_cast (show 1 < S.q i from S.two_le i)

lemma pos (i : ι) : 0 < (S.q i : ℝ) := zero_lt_one.trans (S.one_lt _)

lemma L_pos (i : ι) : 0 < S.L i := Real.log_pos (S.one_lt _)

@[simp] lemma exp_L (i : ι) : Real.exp (S.L i) = S.q i := Real.exp_log (S.pos _)

lemma finite_le (X : ℝ) : {i | (S.q i : ℝ) ≤ X}.Finite := by
  refine (S.finite ⌈X⌉₊).subset ?_
  intro i (h : (S.q i : ℝ) ≤ X)
  show S.q i ≤ ⌈X⌉₊
  exact_mod_cast h.trans (Nat.le_ceil X)

/-- Primes of norm ≤ `X`. -/
def through (X : ℝ) : Finset ι := (S.finite_le X).toFinset

@[simp] lemma mem_through {i : ι} {X : ℝ} : i ∈ S.through X ↔ (S.q i : ℝ) ≤ X :=
  Set.Finite.mem_toFinset _

lemma through_mono : Monotone S.through :=
  fun _ _ h _ hi => S.mem_through.mpr ((S.mem_through.mp hi).trans h)

lemma finite_window {s : Set ℝ} (hs : BddAbove s) : (S.L ⁻¹' s).Finite := by
  obtain ⟨T, h⟩ := hs
  refine (S.finite_le (Real.exp T)).subset ?_
  intro i (hi : S.L i ∈ s)
  show (S.q i : ℝ) ≤ Real.exp T
  rw [← S.exp_L, Real.exp_le_exp]
  exact h hi

open Classical in
/-- Primes in a logarithmic window. Use when `s` is bounded above. -/
def window (s : Set ℝ) : Finset ι :=
  if hs : BddAbove s then (S.finite_window hs).toFinset else ∅

lemma mem_window {s : Set ℝ} (hs : BddAbove s) {i : ι} :
    i ∈ S.window s ↔ S.L i ∈ s := by simp [window, hs]

lemma window_Iic (T : ℝ) : S.window (Iic T) = S.through (Real.exp T) := by
  ext i
  rw [S.mem_window bddAbove_Iic, S.mem_through, ← S.exp_L, Real.exp_le_exp, mem_Iic]

variable {E : Type} [AddCommMonoid E] [SMul ℝ E]

/-- Chebyshev sum through `X`, endpoint inclusive. -/
def theta (w : ι → E) (X : ℝ) : E := ∑ i ∈ S.through X, S.L i • w i

/-- Logarithmic mass, with the weight `(log q)/q`. -/
def mass (w : ι → E) (s : Set ℝ) : E := ∑ i ∈ S.window s, (S.L i / S.q i) • w i

/-- Logarithmic weight `log q`, not divided by the norm. -/
def total (w : ι → E) (s : Set ℝ) : E := ∑ i ∈ S.window s, S.L i • w i

lemma total_Iic (w : ι → E) (T : ℝ) : S.total w (Iic T) = S.theta w (Real.exp T) := by
  rw [total, window_Iic, theta]

end Size

/-- Two relative error rates in log-time `T`. -/
inductive Rate
| std
| sharp

/-- Relative error scale. For the sharp scale `c` is unused. -/
def Rate.decay (r : Rate) (c T : ℝ) : ℝ :=
  match r with
  | .std => Real.exp (-c * √T)
  | .sharp => Real.exp (-T / 2) * (1 + T) ^ 2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Prime theorem with some error rate. -/
def HasPrimeLaw (r : Rate) (S : Size ι) (w : ι → E) (d : E) : Prop :=
  ∃ c > 0, ∃ C > 0, ∀ X : ℝ, 1 ≤ X →
    ‖S.theta w X - X • d‖ ≤ C * X * r.decay c (Real.log X)

variable (S : Size ι) (w : ι → E) (d : E)

/-- Prime theorem with classical-strength error (constants may depend on everything). -/
abbrev HasPNT : Prop := HasPrimeLaw .std S w d

/-- Prime theorem with GRH-strength error (constants may depend on everything). -/
abbrev HasSharpPNT := HasPrimeLaw .sharp S w d

end OAI.NumberTheory.Langlands.PNT
