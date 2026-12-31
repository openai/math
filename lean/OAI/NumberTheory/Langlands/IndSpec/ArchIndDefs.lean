module

public import OAI.MeasureTheory.Langlands.InvariantMapOrZero
public import OAI.NumberTheory.Langlands.HilbRepDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Defs

/-!
# Hilbert induction: definitions

This file is shared just to define the Hilbert representation `IndSpec.ind`.
In applications to Paper 6 it is normalized parabolic induction for GL over an
archimedean local field. This is an external classical ingredient built here.
It is characterized by the compact model (completion of continuous sections),
so can also be used for defining the archimedean local Langlands parameter.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped InnerProductSpace
open _root_.MeasureTheory

/-- Data for normalized induction. In our uses:
* `G`: ambient group, `P`: subgroup, `M`: Levi quotient;
* `G = P K` with `K` compact;
* `G` unimodular and `half` the square root of the modulus on `P`.
The hypotheses are not bundled with the data. -/
structure IndSpec (G P M : Type) [Group G] [Group P] [Group M] where
  K : Subgroup G
  emb : P →* G
  proj : P →* M
  half : P →* ℝ

namespace IndSpec

open MeasureTheory.Langlands

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace M] (s : IndSpec G P M)

open Classical in
/-- Average on `K` with probability Haar measure (in the compact
second-countable topological group case). The a.e. condition expresses left
invariance on a general σ-algebra as in `invariant_mapOrZero_iff`. -/
def kMean (f : G → ℂ) : ℂ :=
  letI := borel s.K
  if h : ∃ μ : Measure s.K, (μ.IsMulLeftInvariant ∧ AEMeasurableLeftTranslations μ) ∧
      IsProbabilityMeasure μ then
    ∫ k : s.K, f k ∂h.choose
  else 0

variable (τ : HilbRep M)

omit [TopologicalSpace G] in
/-- Transformation law of a section. -/
def Transforms (f : G → τ) : Prop :=
  ∀ (p : P) (g : G), f (s.emb p * g) = (s.half p : ℂ) • τ.ρ (s.proj p) (f g)

/-- Continuous sections in the induced representation. -/
def sections : Submodule ℂ (G → τ) where
  carrier := {f | Continuous f ∧ s.Transforms τ f}
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨hf.add hg, fun p x => ?_⟩
    rw [Pi.add_apply, hf', hg', Pi.add_apply, map_add, smul_add]
  zero_mem' := by
    refine ⟨continuous_const, fun p x => ?_⟩
    simp only [Pi.zero_apply, map_zero, smul_zero]
  smul_mem' := by
    rintro z f ⟨hf, hf'⟩
    refine ⟨continuous_const.smul hf, fun p x => ?_⟩
    rw [Pi.smul_apply, hf', Pi.smul_apply, map_smul, smul_comm]

/-- Compact-model property. `π` with `j` is obtained by completion
for the indicated inner product and the action extends right translation. -/
structure CompactModel (π : HilbRep G) (j : s.sections τ →ₗ[ℂ] π) : Prop where
  dense : DenseRange j
  inner_eq (f f') :
    ⟪j f, j f'⟫_ℂ = s.kMean (fun g => ⟪f.val g, f'.val g⟫_ℂ)
  action (g : G) (f f' : s.sections τ) (e : ∀ x, f'.val x = f.val (x * g)) :
    π.ρ g (j f) = j f'

open Classical in
/-- Induced representation (dummy fallback, not used where model exists).
Specified up to canonical isometric isomorphism respecting the section model. -/
def ind : HilbRep G :=
  if h : ∃ π, ∃ j, s.CompactModel τ π j then h.choose
  else { V := ℂ
         ρ := 1
         continuous_ρ := fun _ => continuous_const }

open Classical in
/-- Embedding of continuous sections (with dummy fallback). -/
def encode : s.sections τ →ₗ[ℂ] s.ind τ :=
  if h : ∃ j, s.CompactModel τ (s.ind τ) j then h.choose else 0

end IndSpec
end OAI.NumberTheory.Langlands
