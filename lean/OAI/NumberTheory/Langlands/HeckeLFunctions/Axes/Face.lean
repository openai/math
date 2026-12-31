module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Kit.Growth
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Faces

For one active leg the §12 product realization comes with a sequence of
placements. That leg stays at 1 and all other legs go to the far past.
Ranks converge along an ultrafilter. The height bound here is just to
perform horizon tests.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

open Filter Topology TimeGroup
open FundamentalCurve Pairing

variable {k : Type} [Field k] {n : ℕ} (K : Kit k)

/-- Background at the ordinary placements. -/
abbrev BG (n : ℕ) := (K.g.stage (K.ord n).c).backdrop

/-- Background action at a placement. -/
abbrev atPose (p : K.Pose n) : BG K n →ₐ[k] K.R :=
  (K.g.stage _).evaluate p

variable {K}

theorem strict (v : K.Valid) (p : K.Pose n) (x) :
    K.s.Strict (atPose K p x) := by
  obtain ⟨_,h⟩ := x.prop
  exact (v.op.covariant h).strict p

theorem growth (v : K.Valid) (x : BG K n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, K.s.height (atPose K p x) ≤ C * K.weight p := by
  obtain ⟨_,h⟩ := x.prop
  obtain ⟨C,hC,hg⟩ := v.op.growth h 1
  refine ⟨C,hC,fun p => hg p ?_⟩
  intro i j h
  have : i = j := ((K.ord n).part_iff.mp h)
  simp [this]

variable (X : Axes K n)

/-- A witness to rank convergence from one active placement sequence. -/
structure Face (i : Fin n) where
  l : Ultrafilter ℕ
  z : ℕ → K.Pose n
  here : ∀ᶠ m in l, z m i = 1
  bound : ∃ C : ℝ, ∀ᶠ m in l, K.weight (z m) ≤ C
  escape (C : Set K.G.Z) : IsCompact C →
    ∀ᶠ m in l, ∀ i j, i ≠ j → z m i / z m j ∉ C
  rank (x : BG K n) :
    Tendsto (fun m => K.s.rank (atPose K (z m) x)) l (𝓝 (X.s.rank (X.read x)))

namespace Face

variable {X} {i : Fin n} (f : X.Face i)

/-- The height bound required in horizon testing. -/
theorem growth (v : K.Valid) (x : BG K n) :
    ∃ C, ∀ᶠ m in f.l, K.s.height (atPose K (f.z m) x) ≤ C := by
  obtain ⟨D,hD,hg⟩ := Axes.growth v x
  obtain ⟨C,h⟩ := f.bound
  exact ⟨_,h.mono fun _ h =>
    (hg _).trans (mul_le_mul_of_nonneg_left h hD)⟩

variable [K.s.Play K.g.model] [Scores.Play X.d X.s]
include f

/-- Pass eventual invertibility to the axis reading. -/
theorem unit {x} (C : Set K.G.Z) (hC : IsCompact C)
    (h : ∀ p : K.Pose n, (∀ i j, i ≠ j → p i / p j ∉ C) →
      IsUnit (atPose K p x)) :
    IsUnit (X.read x) := by
  refine X.s.rank_eq_one.mp (tendsto_nhds_unique (f.rank x) ?_)
  apply tendsto_const_nhds.congr'
  exact (f.escape C hC).mono fun m hz => (K.s.rank_eq_one.mpr (h _ hz)).symm

end Face

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes
