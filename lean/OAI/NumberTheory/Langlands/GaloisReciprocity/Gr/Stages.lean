module

public import OAI.NumberTheory.Langlands.RankStair
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Realizing a single graded map
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open Combinatorics.Langlands

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L]
  [CompleteLattice M] [Ranked M]
  [CompleteLattice N] [Ranked N]

/-- The lattice-homomorphism credential (also tracked rank and mass). -/
structure Fit (k : ℝ) (f : L → M) : Prop where
  rank x : rk (f x) = k * rk x
  gap x y : Langlands.gap (f x) (f y) = k * Langlands.gap x y
  mass : rk (⊤ : M) = k * rk (⊤ : L)

variable {k : ℝ} {f : L → M}

theorem Fit.mono (h : Fit k f) : Monotone f := by
  intro x y he
  rw [← gap_eq_zero, h.gap, gap_eq_zero.mpr he, mul_zero]

theorem Fit.inf (h : Fit k f) (x y) : f (x ⊓ y) = f x ⊓ f y := by
  refine eq_of_le_of_rk_ge (le_inf (h.mono inf_le_left) (h.mono inf_le_right)) ?_
  have a := h.gap x y
  rw [Langlands.gap, Langlands.gap, h.rank, mul_sub, sub_right_inj] at a
  rw [h.rank, a]

theorem Fit.sup (h : Fit k f) (x y) : f (x ⊔ y) = f x ⊔ f y := by
  symm
  refine eq_of_le_of_rk_ge (sup_le (h.mono le_sup_left) (h.mono le_sup_right)) ?_
  have a := h.gap x y
  rw [gap_eq, gap_eq, h.rank, mul_sub, sub_left_inj] at a
  rw [h.rank, a]

theorem Fit.top (h : Fit k f) : f ⊤ = ⊤ :=
  eq_of_le_of_rk_ge le_top (by rw [h.rank, h.mass])

theorem Fit.then_unit {g : M → N} (h : Fit k f) (hg : Fit 1 g) :
    Fit k (g ∘ f) where
  rank x := by rw [Function.comp_apply, hg.rank, h.rank, one_mul]
  gap x y := by rw [Function.comp_apply, Function.comp_apply, hg.gap, h.gap, one_mul]
  mass := by rw [hg.mass, h.mass, one_mul]

variable [CutOK L] {n : ℕ}

theorem Fit.bot [CutOK M] (h : Fit k f) : f ⊥ = ⊥ :=
  (eq_of_le_of_rk_ge bot_le (by rw [h.rank, rk_bot, rk_bot, mul_zero])).symm

/-- Grading followed by a fit. -/
def Stages (c : RankStair n L) (k : ℝ) (φ : L → M) : Prop :=
  ∃ g : c.Gr → M, Fit k g ∧ ∀ x, g (c.grade x) = φ x

variable {c : RankStair n L} {φ : L → M}

theorem Stages.rank (h : Stages c k φ) (x) : rk (φ x) = k * rk x := by
  obtain ⟨g, hg, e⟩ := h
  simp [← e x, hg.rank]

theorem Stages.top (h : Stages c k φ) : φ ⊤ = ⊤ := by
  obtain ⟨g, hg, e⟩ := h
  simp [← e, hg.top]

theorem mass_grade (c : RankStair n L) : rk (⊤ : c.Gr) = rk (⊤ : L) := by
  simpa using c.grade.rk_apply ⊤

omit [CutOK L] in
theorem gap_val {x y : L} {h : x ≤ y} (u v : RankIcc h) :
    gap u.val v.val = gap u v := by
  rw [gap, gap]
  exact (sub_sub_sub_cancel_right _ _ _).symm

variable [CutOK M]

theorem Stages.pre {d : RankStair n M} {ψ : M → N}
    (h : Stages d 1 ψ) (hf : Fit k f) (e : ∀ j, f (c j) = d j) :
    Stages c k (ψ ∘ f) := by
  let g (x : c.Gr) : d.Gr := fun j => ⟨f (x j).val,
    (e _).ge.trans (hf.mono (x j).2), (hf.mono (x j).3).trans (e _).le⟩
  have hg : Fit k g := by
    constructor
    · intro x
      rw [rk_pi, rk_pi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change rk (f (x j).val) - rk (d _) = k * (_ - _)
      rw [← e, hf.rank, hf.rank, mul_sub]
    · intro x y
      rw [gap_pi, gap_pi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← gap_val, ← gap_val]
      exact hf.gap ..
    · rw [mass_grade, mass_grade, hf.mass]
  have eq x : g (c.grade x) = d.grade (f x) := by
    refine funext fun j => RankIcc.ext ?_
    change f (grCut _ _ _) = grCut _ _ _
    rw [grCut, grCut, hf.sup, hf.inf, e, e]
  obtain ⟨u, hu, he⟩ := h
  exact ⟨u ∘ g, hg.then_unit hu, fun x => by rw [Function.comp_apply, eq, he]; rfl⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
