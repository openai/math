module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import OAI.NumberTheory.Langlands.Grading.Grade
public import OAI.NumberTheory.Langlands.Panel

/-!
# Vertical matchings

Interface for purity by mixed moments. Vertical structure furnished by strips.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

abbrev BandID (n d : ℕ) := Fin n × Fin (d + 1)

variable {n d : ℕ} {V : BandID n d → Type}

variable {C : Ac} [Abel C]

/-- A split for each of the `n(d+1)` bands, indexed by vertices of the band. -/
abbrev Chart (X : C) (V : BandID n d → Type) :=
  ∀ b : BandID n d, Split X (V b)

def blocks {X : C} (c : Chart X V) (v : Sigma V) : Sb X :=
  (c v.1).block v.2

/-- The j-th site in a tuple through a row. -/
abbrev site {i : Fin n} (v : ∀ j, V (i, j)) (j : Fin (d + 1)) : Sigma V :=
  ⟨(i, j), v j⟩

variable [Measured C] {X : C}

/-- Grading possible at each row i. After grading, the splits are
* unchanged up to small alignment error, strictly after i
* matched across row i along the given predicate, by approximate common split.

Error measured using len. -/
def Vertical (ε : ℝ) (c : Chart X V)
    (run : ∀ i : Fin n, (∀ j, V (i, j)) → Prop) : Prop :=
  ∀ i : Fin n, ∃ (h : ℕ) (g : Grading X X (Fin h)) (c' : Chart X V)
    (L : Type) (_ : Fintype L) (S : Split X L)
    (f : L → ∀ j, V (i, j)),
      (∀ b : BandID n d, i ≤ b.1 → g.Blockwise (c b) (c' b)) ∧
      (∀ b : BandID n d, i < b.1 →
        (c' b).layout.Aligns (len C) (c b).layout ε) ∧
      (∀ l, run i (f l)) ∧
      (∀ j, S.layout.Refines (len C) (c' (i, j)).layout (fun l => f l j) ε)

/-- A specification for the Gaussian panel we need in the surrounding category. -/
structure Need where
  Ω : Type
  [fin : Fintype Ω]
  [ne : Nonempty Ω]
  rate : ℝ
  pos : 0 < rate

attribute [instance] Need.fin Need.ne

variable (C)

/-- Availability of the prescribed panel. -/
def Need.Ok (req : Need) : Prop :=
  LengthComplete C ∧ ∃ (D : Ac.{0}) (_ : Abel D) (_ : Measured D) (_ : LengthComplete D)
    (P : Panel req.Ω C D), P.rate = req.rate

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
