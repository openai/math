module

public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Multiple zeta values and target statements

Here indices are in the **increasing** convention, so the condition ≥ 2 is on the
last entry. Hoffman words are encoded by `List Bool`, with `false` for 3 and
`true` for 2. Thus the Bool order agrees with the alphabet order 3 < 2 specified
for Lyndon words. See paper 2, `thm:headline`, `thm:mzv-generators`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

/-- Empty or positive entries with last entry ≥ 2. -/
def Admissible (s : List ℕ) : Prop :=
  (∀ k ∈ s, 0 < k) ∧ ∀ k, s.getLast? = some k → 2 ≤ k

/-- Defining summand. Values of `m` are shifted up by one. -/
def mzvTerm (s : List ℕ) (m : {m : Fin s.length → ℕ // StrictMono m}) : ℝ :=
  ∏ i : Fin s.length, 1 / ((m.val i : ℝ) + 1) ^ (s.get i)

/-- Multiple zeta value. Used on admissible inputs. -/
def mzv (s : List ℕ) : ℝ := ∑' m, mzvTerm s m

/-- Letter in the alphabet 3 < 2. -/
def digit (b : Bool) : ℕ := if b then 2 else 3

def digits (w : List Bool) : List ℕ := w.map digit

/-- Hoffman-word weight. -/
def weight (w : List Bool) : ℕ := (digits w).sum

/-- The Hoffman family, including weight zero. -/
def hoffman (w : List Bool) : ℂ := mzv (digits w)

/-- Nonempty, lexicographically smaller than each proper nonempty suffix. -/
def Lyndon (w : List Bool) : Prop :=
  w ≠ [] ∧ ∀ v, v ≠ [] → v ≠ w → v <:+ w → w < v

/-- Lyndon words with at least two threes. -/
abbrev Multi := {w : List Bool // Lyndon w ∧ 2 ≤ w.count false}

/-- The family S in `thm:mzv-generators`. -/
def genS : ℕ ⊕ Multi → ℂ
  | .inl n => riemannZeta (2 * n + 3)
  | .inr w => hoffman w.1

/-- π² together with S. -/
def generators : Option (ℕ ⊕ Multi) → ℂ
  | none => (Real.pi : ℂ) ^ 2
  | some j => genS j

def generatorsWeight : Option (ℕ ⊕ Multi) → ℕ
  | none => 2
  | some (.inl n) => 2 * n + 3
  | some (.inr w) => weight w.1

variable (E : Type*) [Field E] [Algebra E ℂ]

/-- Span in a given weight. -/
def mzvSpace (n : ℕ) : Submodule E ℂ :=
  Submodule.span E {z | ∃ s, Admissible s ∧ s.sum = n ∧ (mzv s : ℂ) = z}

/-- E-algebra of multiple zeta values. -/
def mzvAlgebra : Subalgebra E ℂ :=
  Algebra.adjoin E {z | ∃ s, Admissible s ∧ (mzv s : ℂ) = z}

def HoffmanBasisOver : Prop :=
  LinearIndependent E hoffman ∧
  (mzvAlgebra E).toSubmodule = Submodule.span E (Set.range hoffman) ∧
  ∀ n,
    mzvSpace E n = Submodule.span E (hoffman '' {w | weight w = n}) ∧
    (Module.finrank E (mzvSpace E n) : ℚ) =
      PowerSeries.coeff n
        ((1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 : PowerSeries ℚ)⁻¹)

def FreeGeneratorsOver : Prop :=
  AlgebraicIndependent E generators ∧
  mzvAlgebra E = Algebra.adjoin E (Set.range generators) ∧
  ∀ n, mzvSpace E n =
    Submodule.span E
      ((fun d : Option (ℕ ⊕ Multi) →₀ ℕ => d.prod (fun i k => generators i ^ k)) ''
        {d | d.sum (fun i k => generatorsWeight i * k) = n})

/-! ## Targets -/

/-- First assertion of `thm:headline`. -/
def PiOddIndependent : Prop :=
  AlgebraicIndependent qbar
    (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some n => riemannZeta (2 * n + 3))

/-- The Hoffman basis assertion of `thm:headline`, also recording weight dimensions.
Linear independence here is over all weights simultaneously. -/
def HoffmanBasis : Prop :=
  HoffmanBasisOver ℚ ∧ HoffmanBasisOver qbar

/-- The polynomial-algebra assertions over ℚ and over qbar in
`thm:mzv-generators`. The monomial description in each weight is included as well. -/
def FreeGenerators : Prop :=
  FreeGeneratorsOver ℚ ∧ FreeGeneratorsOver qbar

def MZVTranscendence : Prop :=
  ∀ s, Admissible s → s ≠ [] → Transcendental qbar (mzv s : ℂ)

/-- Series convergence, including conventions in depths 0 and 1. -/
def MZVSeries : Prop :=
  (∀ s, Admissible s → Summable (mzvTerm s)) ∧
  mzv [] = 1 ∧
  ∀ n : ℕ, 2 ≤ n → (mzv [n] : ℂ) = riemannZeta n

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
