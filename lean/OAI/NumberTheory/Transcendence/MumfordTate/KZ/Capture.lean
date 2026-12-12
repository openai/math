module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Defs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Period

/-!
# KZ/geometric conversion through Cells (specifications)

For the algorithm we use Cells (complexes of varieties), a generalization
of pairs. In our KZ → Cells construction, all terms will be smooth affine
over ℚ. Moreover the dimension budget for an integral is reflected both in
the dimensions of the varieties and in the Cell degrees (the latter crucial
for the degree bound of §A).

For the other inclusion the Cell may be arbitrary, even over an algebraic
extension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ

open AlgebraicGeometry


/-- The cells used for the d-variable KZ → Cells conversion have degree
at each term equal to minus the dimension of the smooth affine variety
there (at most d dimensional). -/
structure Suitable (d : ℕ) (X : Cell (SchFT ℚ)) : Prop where
  affine (i) : IsAffine (X.X i).X
  dimension (i) : ∃ k ≤ d, X.deg i = -(k : ℤ) ∧ SmoothOfRelativeDimension k (X.X i).π

/-- Each d-variable KZ integral is in the ℚ-span of matrix entries of
suitable Cells (on total cohomology in degree 0). -/
class CellCapture : Prop where
  capture (s : ℚ →+* ℂ) {d : ℕ} {x : ℝ} (hx : IsRealPeriodIn d x)
    (M : Submodule ℚ ℂ)
    (h : ∀ (X : Cell (SchFT ℚ)), Suitable d X →
      ∀ n (r : X.Frames s 0 (Fin n)) a b, r.period⁻¹ a b ∈ M) :
    (x : ℂ) ∈ M

/-- Matrix entries (de Rham to Betti) belong to the KZ ring. -/
class CellReverse : Prop where
  mem {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {s : K →+* ℂ} {X : Cell (SchFT K)} {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]
    (r : X.Frames s i n) (a b : n) :
    r.period⁻¹ a b ∈ periodRing

lemma Suitable.ge {d : ℕ} {X : Cell (SchFT ℚ)} (h : Suitable d X) (i) :
    -(d : ℤ) ≤ X.deg i := by
  obtain ⟨k, hk, e, -⟩ := h.dimension i
  omega

lemma CellCapture.le [CellCapture] (s : ℚ →+* ℂ) (M : Subalgebra qbar ℂ)
    (h : ∀ (X : Cell (SchFT ℚ)) n (r : X.Frames s 0 (Fin n)) a b, r.period⁻¹ a b ∈ M) :
    periodRing ≤ M := by
  rw [periodRing, Algebra.adjoin_le_iff]
  rintro _ ⟨x, ⟨d, hx⟩, rfl⟩
  exact CellCapture.capture s hx (M.toSubmodule.restrictScalars ℚ) (fun X _ => h X)

lemma CellCapture.field_le [CellCapture] (s : ℚ →+* ℂ) (M : IntermediateField qbar ℂ)
    (h : ∀ (X : Cell (SchFT ℚ)) n (r : X.Frames s 0 (Fin n)) a b, r.period⁻¹ a b ∈ M) :
    periodField ≤ M :=
  IntermediateField.adjoin_le_iff.mpr (CellCapture.le s M.toSubalgebra h)

end OAI.NumberTheory.Transcendence.KZ
