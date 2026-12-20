module

public import OAI.NumberTheory.ShaAV.Line.Standard
public import OAI.NumberTheory.ShaAV.Inf.Arc


@[expose] public section
noncomputable section

namespace SAV.MX

open Classical

variable (X : AV)

/-- Word pairs for indexing atoms. -/
abbrev Atom (l m n : ℕ) :=
  (Fin (4 ^ l * m) → X.ι) × (Fin n → X.ι)

lemma card_atom (l m n : ℕ) :
    Fintype.card (Atom X l m n) = Fintype.card X.ι ^ (4 ^ l * m + n) := by
  simp [Atom, pow_add]

/-- Product form for a word pair. -/
def atom (l m n : ℕ) (a : Atom X l m n) (x : X) : ℂ :=
  (∏ i, X.coord x (a.1 i)) *
    ∏ i, (X.normer (2 ^ l) x * X.coord ((2 ^ l : ℕ) • x) (a.2 i))

/-- Linear combinations (the columns of a matrix of coefficients). -/
def columns {l m n : ℕ} {κ : Type}
    (A : Matrix (Atom X l m n) κ ℂ) (c : κ) : X → ℂ :=
  ∑ a, A a c • atom X l m n a

variable (b : X.ι → ℂ)

/-- Pullback of the linear form `b`. -/
def frame (l : ℕ) (x : X) : ℂ :=
  X.normer (2 ^ l) x * (b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x))

variable {σ : Type*}

/-- Evaluation normalized by the pole frame. -/
def frameEval (l J : ℕ) (t : X.Arc σ) (f : X → ℂ) : MvPowerSeries σ ℂ :=
  t.form (4 ^ l * J) f * (t.form (4 ^ l) (frame X b l))⁻¹ ^ J

end SAV.MX
