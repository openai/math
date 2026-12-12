module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# Local period mappings

Predicates on local families of filtrations used to state our variant of the finite fibers
lemma (Manuscript 1, lem:H-fibers).

We only ask for **local** data. One observes pointwise invariants, to wit, sets of filtrations
on a fixed model space with polarization and marking data. Locally, either there are no
observations, or one can represent the observations as the successive orbits of a holomorphic
horizontal family. Thus users need only local trivializations, not any specific formalism for
local systems/manifolds.

We allow a general complex vector space; no real structure needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

open Filter Topology

/-- Polarization and marking data for comparison with a fixed model.
`Λ` can be the lattice; it need only fix enough data to rigidify up to a discrete group. -/
structure Model (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  /-- Indefinite Hermitian form; convention: sign `(-1)^p` on the piece of first degree `p`. -/
  h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ
  symm : h.IsSymm
  nondeg : h.SeparatingRight
  /-- Discrete marking data. -/
  Λ : Set V
  spans : Submodule.span ℂ Λ = ⊤
  closed : IsClosed Λ
  discrete : IsDiscrete Λ
  /-- First and last Hodge indices allowed. -/
  lo : ℤ
  hi : ℤ
  le : lo ≤ hi

/-- Raw filtration type on `V`. -/
abbrev Fil (V : Type*) [AddCommGroup V] [Module ℂ V] := ℤ → Submodule ℂ V

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Polarized flag. Strict positivity on the graded pieces expressed directly on the
orthogonal complement of the next step. This already implies nonsingularity of the
restriction of the polarization to every step. -/
structure Model.Positive (M : Model V) (F : Fil V) : Prop where
  anti : Antitone F
  top : F M.lo = ⊤
  bot : F (M.hi + 1) = ⊥
  pos (p : ℤ) (v : V) : v ∈ F p → v ≠ 0 → (∀ w ∈ F (p + 1), M.h w v = 0) →
    0 < (-1 : ℝ)^p * (M.h v v).re

/-- The observation of `F`: remember the filtration up to isometry. -/
def Model.orbit (M : Model V) (F : Fil V) : Set (Fil V) :=
  { F' | ∃ g : V ≃ₗ[ℂ] V, (∀ u v, M.h (g u) (g v) = M.h u v) ∧
    (∀ v, g v ∈ M.Λ ↔ v ∈ M.Λ) ∧
    ∀ p v, g v ∈ F' p ↔ v ∈ F p }

/-- Holomorphic section through the `p`th step. -/
structure IsSection (F : E → Fil V) (x : E) (p : ℤ) (s : E → V) : Prop where
  hol : AnalyticAt ℂ s x
  mem : ∀ᶠ z in 𝓝 x, s z ∈ F z p

/-- Holomorphy and Griffiths transversality test. Only existence of good local lifts needed.
Rank bound is just upper semicontinuity of each rank. -/
structure Horizontal (F : E → Fil V) (x : E) : Prop where
  rank (p : ℤ) : ∀ᶠ z in 𝓝 x,
    Module.finrank ℂ (F z p) ≤ Module.finrank ℂ (F x p)
  lift (p : ℤ) (v : V) : v ∈ F x p →
    ∃ s, IsSection F x p s ∧ s x = v ∧ ∀ a, fderiv ℂ s x a ∈ F x (p-1)

/-- Unseen by all first derivatives of sections (modulo their filtration step),
i.e. in the kernel of the infinitesimal period map. -/
def invisible (F : E → Fil V) (x : E) : Submodule ℂ E where
  carrier := { a | ∀ p s, IsSection F x p s → fderiv ℂ s x a ∈ F x p }
  add_mem' ha hb p s hs := by rw [map_add]; exact add_mem (ha p s hs) (hb p s hs)
  zero_mem' p s _ := by rw [map_zero]; exact zero_mem _
  smul_mem' c _ ha p s hs := by rw [map_smul]; exact Submodule.smul_mem _ _ (ha p s hs)

/-- Good germ of the period mapping, representing `obs`. -/
def Model.Lifts (M : Model V) (obs : E → Set (Fil V)) (F : E → Fil V) (x : E) : Prop :=
  ∀ᶠ z in 𝓝 x, M.Positive (F z) ∧ Horizontal F z ∧ obs z = M.orbit (F z)

end OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
