module

public import OAI.Analysis.Langlands.RealOrth
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Grid spectrum API

P4: from dissociated exchangeable array lattice rank data, extract
bits, cocycle and section on blocks, changing with row.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set ProbabilityTheory

namespace OAI.Probability.Langlands.GridSpectrum

/-- Row-column square. -/
abbrev Square (α : Type*) := ℕ → ℕ → α

def reindex {α : Type*} (f g : ℕ → ℕ) (s : Square α) : Square α :=
  fun i j ↦ s (f i) (g j)

def Exchangeable {α : Type*} [MeasurableSpace α] (μ : Measure (Square α)) : Prop :=
  ∀ f g : Equiv.Perm ℕ, μ.map (reindex f g) = μ

def Dissociated {α : Type*} [MeasurableSpace α] (μ : Measure (Square α)) : Prop :=
  ∀ f₁ f₂ g₁ g₂ : ℕ ↪ ℕ, Disjoint (range f₁) (range f₂) → Disjoint (range g₁) (range g₂) →
    IndepFun (reindex f₁ g₁) (reindex f₂ g₂) μ

def Stable (μ : Measure (Square ℝ)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n : ℕ,
    μ {s | ∀ i j k, i < j → j < k → k < n → s i j + δ ≤ s k j} = 0

def threshold (t : ℝ) (s : Square ℝ) : Square Bool :=
  fun i j ↦ decide (t ≤ s i j)

/-- Grid connecting two blocks. -/
abbrev Cross := Bool × ℕ → Bool × ℕ → Bool

/-- Grid on one block plus one extra row. -/
abbrev Extra := Option ℕ → ℕ → Bool

/-- Countably many blocks (each with countably many rows and columns) and two extra rows. -/
structure Test where
  row : (ℕ × ℕ) ⊕ Bool ↪ ℕ
  col : ℕ × ℕ ↪ ℕ

def Test.cross (a : Test) (i j : ℕ) (s : Square Bool) : Cross :=
  fun x y ↦ s (a.row (.inl (cond x.1 j i, x.2))) (a.col (cond y.1 j i, y.2))

def Test.extra (a : Test) (i : ℕ) (b : Bool) (s : Square Bool) : Extra :=
  fun x y ↦ s (a.row (x.elim (.inr b) (fun k ↦ .inl (i,k)))) (a.col (i,y))

open scoped Analysis.Langlands.RealOrth

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Orth (n : ℕ) := Vec n ≃ₗᵢ[ℝ] Vec n
abbrev Ball (n : ℕ) : Type := Metric.closedBall (0 : Vec n) 1

example (n : ℕ) : CompactSpace (Ball n) := inferInstance
example (n : ℕ) : BorelSpace (Ball n) := inferInstance

/-- Spectral data from a bit-grid law: frames, section and cocycle. -/
structure Data (ν : Measure (Square Bool)) where
  n : ℕ
  O : Cross → Orth n
  v : Extra → Ball n
  measurable_O : Measurable O
  measurable_v : Measurable v
  cocycle (a : Test) :
    ∀ᵐ s ∂ν, O (a.cross 0 1 s) * O (a.cross 1 2 s) = O (a.cross 0 2 s)
  section_eq (a : Test) :
    ∀ᵐ s ∂ν, v (a.extra 0 false s) = O (a.cross 0 1 s) • v (a.extra 1 false s)
  varies (a : Test) :
    0 < ν {s | v (a.extra 0 false s) ≠ v (a.extra 0 true s)}

class API : Prop where
  get (μ : Measure (Square ℝ)) [IsProbabilityMeasure μ] (t : ℝ)
    (he : Exchangeable μ) (hd : Dissociated μ) (hs : Stable μ)
    (hv : 0 < μ {s | threshold t s 0 0 ≠ threshold t s 1 0}) :
    Nonempty (Data (μ.map (threshold t)))

@[fun_prop]
lemma measurable_reindex {α : Type*} [MeasurableSpace α] (f g : ℕ → ℕ) :
    Measurable (reindex (α := α) f g) := by unfold reindex; fun_prop

@[fun_prop]
lemma Test.measurable_cross (a : Test) (i j : ℕ) : Measurable (a.cross i j) := by
  unfold cross
  fun_prop

@[fun_prop]
lemma Test.measurable_extra (a : Test) (i : ℕ) (b : Bool) : Measurable (a.extra i b) := by
  unfold extra
  fun_prop

@[fun_prop]
lemma measurable_threshold (t : ℝ) : Measurable (threshold t) := by
  refine Measurable.of_eval (fun i ↦ Measurable.of_eval fun j ↦ ?_)
  have e : (fun s ↦ threshold t s i j) = (fun s ↦ if t ≤ s i j then true else false) := by
    ext s; simp [threshold]
  rw [e]
  exact measurable_const.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const

end OAI.Probability.Langlands.GridSpectrum
