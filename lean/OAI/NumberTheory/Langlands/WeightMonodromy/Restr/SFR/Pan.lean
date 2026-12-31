module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite means and boundary
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open Filter
open scoped Topology

structure Pan (M : Type) where
  s : Finset M
  ne : s.Nonempty

namespace Pan
variable {M : Type} (F : Pan M)

def k : ℝ := (F.s.card : ℝ)⁻¹

theorem pos : 0 < F.k := inv_pos_of_pos (by exact_mod_cast F.ne.card_pos)

def mean (f : F.s → ℝ) := F.k * ∑ i, f i

theorem mean_mono : Monotone F.mean :=
  fun _ _ h => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) F.pos.le

theorem mean_add (f g : F.s → ℝ) :
    F.mean (fun i => f i + g i) = F.mean f + F.mean g := by
  rw [mean, Finset.sum_add_distrib, mul_add]; rfl

theorem mean_const (c : ℝ) : F.mean (fun _ => c) = c := by
  have h : (F.s.card : ℝ) ≠ 0 := by exact_mod_cast F.ne.card_pos.ne'
  simp [mean, k, inv_mul_cancel_left₀ h]

variable (p : M → M)

open Classical in
def edge : Finset F.s := {i | p i ∉ F.s}

theorem mem_edge (i : F.s) : i ∈ F.edge p ↔ p i ∉ F.s := by
  classical
  simp [edge]

def loss : ℝ := F.k * (F.edge p).card

theorem loss_nonneg : 0 ≤ F.loss p := mul_nonneg F.pos.le (Nat.cast_nonneg _)

theorem edge_bound (f : F.s → ℝ) (c : ℝ)
    (inward : ∀ i : F.s, p i ∈ F.s → f i ≤ 0)
    (outward : ∀ i : F.s, p i ∉ F.s → f i ≤ c) :
    F.mean f ≤ F.loss p * c := by
  classical
  have : F.mean f ≤ F.mean fun i => if p i ∉ F.s then c else 0 :=
    F.mean_mono fun i => by
      by_cases h : p i ∈ F.s <;> simp [h]
      · exact inward i h
      · exact outward i h
  refine this.trans_eq ?_
  rw [mean, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, loss, mul_assoc]
  rfl

def Foelner [Add M] (U : UFrame (Pan M)) : Prop :=
  ∀ a : M, Tendsto (fun F => F.loss (· + a)) U.f (𝓝 0)

end Pan
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
