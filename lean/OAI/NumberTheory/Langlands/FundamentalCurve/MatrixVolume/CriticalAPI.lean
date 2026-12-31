module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Schur

/-!
# Critical shortening lengths and the mixed spread estimate
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


/-- Residual on u after eliminating v. -/
def residual [Fintype τ] (D : Sq n ι) (u : κ → ι) (v : τ → ι) :=
  schur (D.submatrix u u) (D.submatrix u v) (D.submatrix v v)

open Classical in
/-- Pivot after eliminating the rest. -/
def pivot [Fintype ι] (D : Sq n ι) (i : ι) : Sq n Unit :=
  residual D (fun _ => i) (Subtype.val : Without i → ι)

open Classical in
def interpolate (D : Sq n ι) (t : ℝ) :=
  (1 : Sq n ι) + t • (D-1)

/-- Length of critical exit, defined by exact determinant ratios.
The pivot r is represented as a one-by-one block matrix. -/
def exitLength (a : ℝ) (r : Sq n Unit) (N j : ℕ) :=
  factor a (interpolate r (((j+1 : ℕ) : ℝ) / N)) /
    factor a (interpolate r ((j : ℝ) / N))

open Classical in
/-- Expand all slots. -/
def leaves (a : ℝ) (N : ι → ℕ) (D : Sq n ι) : Sq n (Copies N) :=
  base a _ + of fun i j =>
    (Real.sqrt (N i.1) * Real.sqrt (N j.1))⁻¹ • (D - 1) i.1 j.1

/-- Prefix at one slot; all leaves retained at other slots. -/
abbrev Kept (N : ι → ℕ) (i : ι) (j : ℕ) :=
  {p : Copies N // p.1 = i → (p.2 : ℕ) ≤ j}

/-- Shortened leaf system: retain through j, shortening width there by
the exit length. Put r = pivot D i. -/
def shortened (a : ℝ) (N : ι → ℕ) (D : Sq n ι) (r : Sq n Unit)
    (i : ι) (j : Fin (N i)) : Sq n (Kept N i j) :=
  bump a ((leaves a N D).submatrix Subtype.val Subtype.val)
    ⟨⟨i,j⟩, fun _ => le_rfl⟩ (- exitLength a r (N i) j)

/-- Two-tier uniformity.

Fix a compact system of positive residuals on κ and ε>0. Suppose D is any
positive augmentation (adding auxiliary/base slots τ) of such a residual.
Then the following estimates hold whenever all residual-slot counts are
large enough (threshold uniform), and auxiliary-slot counts are also
large enough (threshold depends on D, not on residual-slot counts).
-/
def Critical (A : StarSubalgebra ℝ (Mat n)) (a : ℝ) (V : Volume n) : Prop :=
  ∀ {κ : Type} [Fintype κ] {K : Set (Sq n κ)}, IsCompact K → (∀ H ∈ K, Pos H) →
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ,
    ∀ {ι τ : Type} [Fintype ι] [Fintype τ] (u : κ → ι) (v : τ → ι),
      Function.Bijective (Sum.elim u v) →
    ∀ D : Sq n ι, Herm A D → Pos D → residual D u v ∈ K →
      ∃ n₁ : ℕ, ∀ N : ι → ℕ, (∀ i, n₀ ≤ N (u i)) → (∀ i, n₁ ≤ N (v i)) →
        |V.v (leaves a N D) - factor a D| ≤ ε * factor a (D.submatrix v v) ∧
        ∀ i j, N (u i) * V.v (shortened a N D (pivot D (u i)) (u i) j)
          ≤ ε * factor a (D.submatrix v v)

class CriticalTheorem : Prop where
  result {n : ℕ} {A : StarSubalgebra ℝ (Mat n)} {a : ℝ} {V : Volume n} :
    Laws A a V → Critical A a V

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
