module

public import OAI.NumberTheory.Langlands.Mask.Basic
public import OAI.NumberTheory.Langlands.RankHom
import OAI.NumberTheory.Langlands.RankHomLimit
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Recovering a mask family from test ranks

Elementary argument used in Papers 4–5 to recover contact kernels after constructing rich
lists of point tests, as in vert:intersection. Here families of cuts are indexed by a mask
(e.g., a relatively compact Jordan set). They have a **budget** on each mask, and union should
go to sum except the sum needn't be direct.
Suppose test cuts, not known to respect this rule, are contained in a budget-respecting split
family. If the test cuts are *rich* — their ranks exhaust the budget, in aggregate, over
refinements — they are this family.

Our orientation: the point tests in Paper 4 would be subobjects of the dual library. Join is
sum. Compare also `LatticeModifications.MaskBound` etc, expressed directly with kernels in the
original library.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Mask

variable {M X : Type*} [GeneralizedBooleanAlgebra M] [Lattice X] [Ranked X]

/-- The sum of deficits after a partition into cells.

We charge the full budget per cell separately; this makes sense without additivity. -/
def deficit (x : M → X) (μ : M → ℝ) {a : M} (p : Finpartition a) : ℝ :=
  ∑ b ∈ p.parts, (μ b - rk (x b))

/-- The cut family achieves its budget after refinement. -/
def Rich (x : M → X) (μ : M → ℝ) : Prop :=
  ∀ a : M, ∀ ε > 0, ∃ p : Finpartition a, deficit x μ p < ε

variable [OrderBot X]

/-- A cut family that respects subdivision and the budget. -/
structure Split (x : M → X) (μ : M → ℝ) : Prop where
  mono : Monotone x
  split (a : M) (p : Finpartition a) : p.parts.sup x = x a
  bound (a : M) : rk (x a) ≤ μ a

private theorem sup_gap {ι : Type*} (s : Finset ι) (x y : ι → X) :
    gap (s.sup x) (s.sup y) ≤ ∑ i ∈ s, gap (x i) (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl ih)
    exact le_trans (le_add_of_nonneg_right (gap_nonneg _ _)) (gap_sup_add_gap_inf ..)

variable {x y : M → X} {μ : M → ℝ}

/-- Estimate the unmatched part upstairs by test deficits after refinement. -/
theorem Split.gap_le_deficit (h : Split y μ) (hmon : Monotone x) (hxy : x ≤ y)
    {a : M} (p : Finpartition a) : gap (y a) (x a) ≤ deficit x μ p := by
  rw [← h.split a p]
  have hxa : p.parts.sup x ≤ x a :=
    Finset.sup_le fun _ hb => hmon (p.le hb)
  refine ((gap_anti_right hxa _).trans (sup_gap ..)).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [gap, inf_eq_right.mpr (hxy b)]
  exact sub_le_sub_right (h.bound b) _

theorem Rich.recovery (h : Rich x μ) (hmon : Monotone x)
    (hxy : x ≤ y) (hy : Split y μ) : x = y := by
  refine le_antisymm hxy fun a => gap_nonpos.mp ?_
  by_contra! hgap
  obtain ⟨p, hp⟩ := h a _ hgap
  exact hp.not_ge (hy.gap_le_deficit hmon hxy p)

omit [OrderBot X] in
theorem Rich.mono (h : Rich x μ) (hxy : x ≤ y) : Rich y μ := by
  intro a ε hε
  obtain ⟨p, hp⟩ := h a ε hε
  exact ⟨p, lt_of_le_of_lt (Finset.sum_le_sum fun b _ =>
    sub_le_sub_left (rk_mono (hxy b)) _) hp⟩

end OAI.NumberTheory.Langlands.Mask

namespace OAI.NumberTheory.Langlands.Mask

variable {M X Y : Type*} [GeneralizedBooleanAlgebra M]
  [Lattice X] [BoundedOrder X] [Ranked X]
  [Lattice Y] [BoundedOrder Y] [Ranked Y]
  {x : M → X} {μ : M → ℝ}

theorem deficit_comp (f : RankHom X Y) {a : M} (p : Finpartition a) :
    deficit (f ∘ x) (fun b ↦ f.scale * μ b) p = f.scale * deficit x μ p := by
  simp [deficit, Finset.mul_sum, mul_sub]

theorem Rich.comp (hx : Rich x μ) (f : RankHom X Y) :
    Rich (f ∘ x) (fun b ↦ f.scale * μ b) := by
  intro a ε h
  rcases f.scale_nonneg.eq_or_lt with hz | hf
  · obtain ⟨p, _⟩ := hx a _ h
    refine ⟨p, ?_⟩
    rw [deficit_comp, ← hz, zero_mul]
    exact h
  · obtain ⟨p, hp⟩ := hx a _ (div_pos h hf)
    exact ⟨p, (deficit_comp f p).trans_lt ((lt_div_iff₀' hf).mp hp)⟩

theorem rich_comp_iff (f : RankHom X Y) (hf : 0 < f.scale) :
    Rich (f ∘ x) (fun b ↦ f.scale * μ b) ↔ Rich x μ := by
  refine ⟨fun h a ε hε ↦ ?_, fun hx ↦ hx.comp _⟩
  obtain ⟨p, hp⟩ := h a _ (mul_pos hf hε)
  rw [deficit_comp] at hp
  exact ⟨p, (mul_lt_mul_iff_right₀ hf).mp hp⟩

theorem Split.comp (hx : Split x μ) (f : RankHom X Y) :
    Split (f ∘ x) (fun b ↦ f.scale * μ b) where
  mono := f.monotone.comp hx.mono
  split a p := by rw [← map_finset_sup, hx.split]; rfl
  bound a := (f.rk_apply _).trans_le (mul_le_mul_of_nonneg_left (hx.bound _) f.scale_nonneg)

theorem split_comp_iff (f : RankHom X Y) (hf : 0 < f.scale) :
    Split (f ∘ x) (fun b ↦ f.scale * μ b) ↔ Split x μ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun hx => hx.comp _⟩
  · exact fun _ _ he ↦ (f.le_iff_le hf _ _).mp (h.mono he)
  · intro a p
    apply f.injective hf
    rw [map_finset_sup]
    exact h.split a p
  · intro a
    exact (mul_le_mul_iff_right₀ hf).mp ((f.rk_apply _).symm.trans_le (h.bound a))

end OAI.NumberTheory.Langlands.Mask
namespace OAI.NumberTheory.Langlands.Mask

variable {M X Y : Type*} [GeneralizedBooleanAlgebra M]
  [CompleteLattice X] [Ranked X] [CompleteLattice Y] [Ranked Y]
  {μ : M → ℝ}

/-- Shed any excess of the mask-wise cuts by refinement. This handles ties of a generic
mask family which before shedding may fail to send union to join (an inclusion instead). -/
def shed (x : M → X) (a : M) : X :=
  ⨅ p : Finpartition a, p.parts.sup x

theorem Split.shed_eq {y x : M → X} (hy : Split y μ) (hr : Rich y μ)
    (hle : y ≤ x) (hb : ∀ a, rk (x a) ≤ μ a) : shed x = y := by
  funext a
  refine le_antisymm (gap_nonpos.mp ?_) (le_iInf fun p => ?_)
  · by_contra! h
    obtain ⟨p, hp⟩ := hr a _ h
    refine hp.not_ge ((gap_mono_left (show shed x a ≤ _ from iInf_le _ p) _).trans ?_)
    rw [← hy.split a p]
    refine (sup_gap _ x y).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [gap, inf_eq_right.mpr (hle b)]
    exact sub_le_sub_right (hb b) _
  · exact (hy.split a p).symm.trans_le (Finset.sup_mono_fun (fun b _ => hle b))

theorem map_shed [RankCC X] [RankCC Y] (f : RankHom X Y) (x : M → X) :
    f ∘ shed x = shed (f ∘ x) := by
  funext a
  simp [shed, f.map_iInf, map_finset_sup]

end OAI.NumberTheory.Langlands.Mask
