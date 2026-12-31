module

public import OAI.NumberTheory.Langlands.PagesProd
public import OAI.Combinatorics.Langlands.LogSize
public import Mathlib.Data.Nat.Log

/-!
# Sparse books

`Book.Sparse` stipulates a distance estimate between readings in terms of their incidence
degrees (cf. *constituents*, J.2). Also here: a padding construction; an ordinary book over
a padded alphabet restricts to a sparse book on the original alphabet.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

variable {Ω : Type}

namespace Reading

/-- Logarithm of cell size. -/
def hidden (r : Reading Ω) : ℝ := Real.log r.part.size

/-- Cells of `s` meeting the given cell of `r`. -/
def meets (r s : Reading Ω) (x : Ω) : Set s.part.Label :=
  s.part.label '' r.part.cell x

/-- Maximum number of cells of `s` meeting a single cell of `r`. -/
def degree (r s : Reading Ω) : ℕ := ⨆ x, (r.meets s x).ncard

def traffic (r s : Reading Ω) : ℝ := Real.log (r.degree s)

/-- Total incidence cost (a metric on readings). -/
def toll (r s : Reading Ω) : ℝ := r.traffic s + s.traffic r
end Reading

def Book.Sparse [Finite Ω] {X : Type*} [Dist X] [Zero X] (B : Book Ω X) : Prop :=
  ∀ r s : Reading Ω, dist (B r.point) (B s.point) ^ 2 ≤ 200 * B.rate * (1 + r.toll s)

namespace Book

def padDepth (Ω : Type) : ℕ := Nat.clog 2 (4 * (Nat.card Ω) ^ 2)

/-- Extra factor for padding to ensure sparsity. -/
abbrev Pad (Ω : Type) := Ω × Fin (2 ^ padDepth Ω)
end Book


universe u

/-- Interface for the padding theorem. -/
def SparsePadding : Prop :=
  ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {X : Type u} [MetricSpace X] [Zero X] [CAT0Cone X]
    (B : Book (Ω × Book.Pad Ω) X), B.left.Sparse

end OAI.NumberTheory.Langlands
