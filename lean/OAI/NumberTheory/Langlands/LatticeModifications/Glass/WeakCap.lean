module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.LowCone
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A coarse cap from a sufficiently large test grid
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open Crystal Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {α : Type*} [Lattice α] [Ranked α] [Lowers α] [OrderBot α]
  {K : Set (ι → ℝ)} {D : (ι → ℝ) → ℝ → α} {u r : ℝ}

def coarseCost (d : ℕ) (u r : ℝ) : ℝ :=
  (u * Real.exp 1) * r^d * d.factorial

lemma coarseCost_nonneg (d : ℕ) (hu : 0 ≤ u) (hr : 0 ≤ r) :
    0 ≤ coarseCost d u r := by unfold coarseCost; positivity

structure WeakCap (K : Set (ι → ℝ)) (D : (ι → ℝ) → ℝ → α) (u : ℝ) : Prop where
  cone : GoodCone K
  declines : Declines (wing K) D
  nonneg : 0 ≤ u
  small {z : ι → ℝ} {h g m : ℝ} :
    z ∈ K → 0 < h → 0 < g → 0 < m → (∀ i, m ≤ z i) →
    TailLE (D z h) ⊥
      ((u * Real.exp g) * (h/m/g) ^ Fintype.card ι)

namespace WeakCap

lemma coarse (w : WeakCap K D u) (hr : 0 < r) :
    SoftCap (wing (narrow K r)) D (coarseCost (Fintype.card ι) u r) := by
  refine SoftCap.winged ?_ (narrow_cone w.cone _)
    (w.declines.restrict ?_) (coarseCost_nonneg _ w.nonneg hr.le)
  · rintro z ⟨hz, m, mp, a, b⟩ h
    rcases le_or_gt h 0 with hh|hh
    · rw [w.declines.free (w.cone.toWing hz) hh, simplexVol_of_nonpos z hh, mul_zero]
      exact tailLE_of_le le_rfl
    refine (w.small hz hh one_pos mp (fun i => (a i).le)).mono ?_
    have bound : ∏ i, z i ≤ (r*m)^Fintype.card ι := by
      simpa using (Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => (w.cone.pos hz i).le)
        (fun i _ => (b i).le))
    rw [simplexVol_of_pos z hh]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity)
        (Finset.prod_pos (fun i _ => w.cone.pos hz i)) bound)
      (coarseCost_nonneg _ w.nonneg hr.le))
    apply le_of_eq
    unfold coarseCost
    rw [div_one, div_pow]
    simp only [mul_pow]
    have := Nat.factorial_pos (Fintype.card ι)
    field_simp
  · exact Set.inter_subset_inter (closure_mono (fun _ h => h.1)) le_rfl

end WeakCap

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
