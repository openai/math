module

public import OAI.NumberTheory.ShaAV.NN.Rank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Spaces of coordinate expansions

Given a tuple `δ` of formal series, we consider the filtration of powers
of their span `space δ`. Our key hypothesis is that this filtration admits
a one-step recursion relative to the span of 1 and the variables.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV.NN

open MvPowerSeries

variable {σ K ι : Type*}

section

variable [CommRing K]

/-- Span of the entries of a tuple. -/
def space (δ : ι → MvPowerSeries σ K) : Submodule K (MvPowerSeries σ K) :=
  Submodule.span K (Set.range δ)

theorem mem_space (δ : ι → MvPowerSeries σ K) (i : ι) : δ i ∈ space δ :=
  Submodule.subset_span (Set.mem_range_self i)

theorem space_le {δ : ι → MvPowerSeries σ K} {U : Submodule K (MvPowerSeries σ K)} :
    space δ ≤ U ↔ ∀ i, δ i ∈ U := by
  simp [space, Submodule.span_le, Set.range_subset_iff]

instance [Finite ι] (δ : ι → MvPowerSeries σ K) : Module.Finite K (space δ) :=
  Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range δ))

theorem map_space {τ : Type*} (φ : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K)
    (δ : ι → MvPowerSeries σ K) :
    (space δ).map φ.toLinearMap = space (φ ∘ δ) := by
  rw [space, Submodule.map_span, ← Set.range_comp]
  rfl

/-- Powers are images of homogeneous polynomials. -/
theorem space_pow (δ : ι → MvPowerSeries σ K) (n : ℕ) :
    space δ ^ n = (MvPolynomial.homogeneousSubmodule ι K n).map
      (MvPolynomial.aeval δ).toLinearMap := by
  rw [← MvPolynomial.homogeneousSubmodule_one_pow, Submodule.map_pow,
    MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp]
  have he : (MvPolynomial.aeval (R := K) δ).toLinearMap ∘ MvPolynomial.X = δ :=
    funext fun _ => MvPolynomial.aeval_X _ _
  rw [he]
  rfl

/-- Words of length `n` in the tuple. -/
def words (δ : ι → MvPowerSeries σ K) (n : ℕ) : (Fin n → ι) → MvPowerSeries σ K :=
  fun w => ∏ i, δ (w i)

theorem space_mul {κ : Type*} (δ : ι → MvPowerSeries σ K) (ε : κ → MvPowerSeries σ K) :
    space δ * space ε = space (fun p : ι × κ => δ p.1 * ε p.2) := by
  apply le_antisymm
  · rw [space, space, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨(i, j), rfl⟩
  · exact space_le.mpr fun _ => Submodule.mul_mem_mul (mem_space _ _) (mem_space _ _)

theorem space_pow_words (δ : ι → MvPowerSeries σ K) (n : ℕ) :
    space δ ^ n = space (words δ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    apply le_antisymm
    · rw [Submodule.one_le]
      simpa [words] using mem_space (words δ 0) Fin.elim0
    · rw [space_le]
      intro w
      simp only [words, Finset.univ_eq_empty, Finset.prod_empty]
      exact Submodule.one_le.mp le_rfl
  | succ n ih =>
    rw [pow_succ', ih, space_mul]
    apply le_antisymm
    · rw [space_le]
      rintro ⟨i, w⟩
      simpa [words, Fin.prod_univ_succ] using mem_space (words δ _) (Fin.cons i w)
    · rw [space_le]
      intro w
      refine Submodule.subset_span ⟨(w 0, fun i => w i.succ), ?_⟩
      exact (Fin.prod_univ_succ (fun i => δ (w i))).symm

variable (σ K) in
def axial : Option σ → MvPowerSeries σ K
  | none => 1
  | some i => X i

variable (σ K) in
/-- Span of `1` and the variables. -/
def axes : Submodule K (MvPowerSeries σ K) := space (axial σ K)

theorem one_mem_axes : 1 ∈ axes σ K := mem_space (axial σ K) none

theorem X_mem_axes (i : σ) : X i ∈ axes σ K := mem_space (axial σ K) (some i)

theorem axes_le {U : Submodule K (MvPowerSeries σ K)} (h1 : 1 ∈ U)
    (hX : ∀ i, X i ∈ U) : axes σ K ≤ U := by
  rw [axes, space_le]
  rintro (_ | i)
  · exact h1
  · exact hX i

end

variable [Field K]

theorem Rec.map {τ : Type*} {δ : ι → MvPowerSeries σ K} {c : ℕ}
    (r : Rec (axes σ K) (space δ) c)
    (φ : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K)
    (hφ : (axes σ K).map φ.toLinearMap = axes τ K) :
    Rec (axes τ K) (space (φ ∘ δ)) c := by
  refine ⟨one_mem_axes, ?_, ?_, ?_⟩
  · rw [← hφ, ← map_space]
    exact Submodule.map_mono r.le
  · haveI := r.finite
    rw [← map_space]
    infer_instance
  · rw [← hφ, ← map_space, ← Submodule.map_pow, ← Submodule.map_pow, ← Submodule.map_mul]
    exact Submodule.map_mono r.step

end SAV.NN
