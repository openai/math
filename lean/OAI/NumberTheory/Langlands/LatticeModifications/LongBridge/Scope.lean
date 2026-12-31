module

public import OAI.NumberTheory.Langlands.Mask.Tiny
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Turret

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Scope ABI for picking cells **after** choosing seasons. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open Filter
open scoped Topology

/-- Timing for scenes. `q` usually `(1-δₙ)j`. -/
structure Clock where
  t : ℕ → ℝ
  q : ℚ → ℕ → ℚ

structure Clock.Valid (c : Clock) : Prop where
  late : Tendsto c.t atTop atTop
  close {j : ℚ} (hj : 0 < j) : Tendsto (fun n => (c.q j n : ℝ)) atTop (𝓝 (j : ℝ))
  room {j : ℚ} (hj : 0 < j) : Tendsto (fun n => ((j : ℝ) - c.q j n) * c.t n) atTop atTop

def Clock.ask (c : Clock) (j : ℚ) (n : ℕ) (x : ℝ) : ℝ :=
  c.q j n + x / c.t n

variable {A : Type} [GeneralizedBooleanAlgebra A]

/-- `N` picks late seasons. `V` picks fine partitions in each season. -/
structure Scope (μ : A → ℝ) (Ω : A) where
  mass : Mask.Add μ
  nonneg : ∀ a, 0 ≤ μ a
  pos : 0 < μ Ω
  N : UFrame ℕ
  late : N.f ≤ atTop
  P : Type
  V : UFrame P
  ci : V.CI
  part : ℕ → P → Finpartition Ω
  fine : ∀ n, Tendsto (part n) V.f atBot

namespace Scope
variable {μ : A → ℝ} {Ω : A} (s : Scope μ Ω)

attribute [instance] ci

instance : s.N.CI := ⟨id, tendsto_id.mono_left s.late⟩

def cells (t : ℕ × s.P) : Finset A := (s.part t.1 t.2).parts.filter (0 < μ ·)

/-- The sum may omit null cells. -/
lemma sum_cells {G : Type*} [AddCommMonoid G] (t : ℕ × s.P) (f : A → G)
    (h : ∀ a, μ a = 0 → f a = 0) :
    ∑ x ∈ s.cells t, f x = ∑ x ∈ (s.part t.1 t.2).parts, f x :=
  Finset.sum_subset (Finset.filter_subset _ _) fun x h₁ h₂ =>
    h x (le_antisymm (not_lt.mp fun hp => h₂ (Finset.mem_filter.mpr ⟨h₁,hp⟩)) (s.nonneg _))

lemma sum_cell_mass (t : ℕ × s.P) : ∑ x ∈ s.cells t, μ x = μ Ω :=
  (s.sum_cells _ _ fun _ => id).trans <| s.mass.sum_parts _

/-- Cell turret, omitting zero masses. -/
@[instance_reducible] def R : Peak.Turret where
  T := ℕ × s.P
  U := s.N.prod s.V
  M t := s.cells t
  has t := by
    have h : (s.cells t).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro e
      exact s.pos.ne ((Finset.sum_empty.symm.trans (congrArg (Finset.sum · μ) e.symm)).trans
        (s.sum_cell_mass t))
    exact h.coe_sort


abbrev cell {t : s.R.T} (x : s.R.M t) : A := x.val

abbrev mask (k : s.R.Pick) (t : s.R.T) : A := s.cell (k t)

lemma cell_pos {t} (x : s.R.M t) : 0 < μ (s.cell x) :=
  (Finset.mem_filter.mp x.prop).2

lemma cell_mem {t} (x : s.R.M t) : s.cell x ∈ (s.part t.1 t.2).parts :=
  (Finset.mem_filter.mp x.prop).1

lemma cell_le {t} (x : s.R.M t) : s.cell x ≤ Ω :=
  Finpartition.le _ (s.cell_mem x)

lemma sum_mass (t) [Fintype (s.R.M t)] : ∑ x : s.R.M t, μ (s.cell x) = μ Ω := by
  refine Eq.trans ?_ (s.sum_cell_mass t)
  exact (Finset.sum_subtype _ (fun _ => Iff.rfl) μ).symm

lemma season : Tendsto (fun t => t.1) s.R.U.f atTop :=
  (s.N.prodFst s.V).tendsto.mono_right s.late

lemma late_fine : Tendsto (fun t => s.part t.1 t.2) s.R.U.f atBot := by
  intro _ h
  exact (s.N.eventually_prod).mpr (Eventually.of_forall fun n => s.fine n h)

lemma in_bits (k : s.R.Pick) : Tendsto (s.mask k) s.R.U.f (Mask.lit μ (Mask.bits Ω)) := by
  intro u h
  change ∀ᶠ t in s.R.U.f, s.mask k t ∈ u
  filter_upwards [s.late_fine.eventually <|
    (Mask.eventually_bits Ω).mp (Mask.eventually_lit.mp h)] with t ht
  exact ht _ (s.cell_mem _) (s.cell_pos _)

end Scope
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
