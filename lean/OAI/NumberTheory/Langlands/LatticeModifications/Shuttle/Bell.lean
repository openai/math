module

public import OAI.NumberTheory.Langlands.Price.Integral
public import OAI.NumberTheory.Langlands.Price.MassDef
import OAI.NumberTheory.Langlands.Price.IntegralBasic
import OAI.NumberTheory.Langlands.Price.Mass

/-!
# Sampling integral phase masses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open CategoryTheory

open Filter Topology

/-- Phase test for degree q. -/
def bell (q : ℤ) : ℝ := -q - 1/2

variable {C : TriCat.{0}} {P : Price C} (h : P.IsIntegral)
include h

lemma ge_phase {m : ℤ} {X : C} (hx : P.High (-m-1) X) : P.Ge (-m) X := by
  have a := h (-m-1) X
  push_cast at a
  simpa using a hx

lemma bell_measure (q : ℤ) (X : C) :
    P.r (bell q) X = P.mass (P.lower (-q) X) - P.mass (P.lower (-q-1) X) := by
  unfold bell
  have e := P.piece_ioc (-q-1/2) (-q-1/2+1) X
  have z : P.Icc (-q) (-q) _ :=
    ⟨ge_phase h (P.high_mono e.1 (by linarith)),
      by simpa using (h.low_iff (k := -q) (by push_cast; linarith)
        (by push_cast; linarith)).mp e.2⟩
  rw [Price.r, P.Z_pure z, turnIm_smul, turnIm_ray,
      show Real.pi * (-q - (-q-1/2:ℝ)) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one,
      P.mass_piece (by linarith), h.mass_lower_eq (k := -q) (by push_cast; linarith)
        (by push_cast; linarith),
      h.mass_lower_eq (k := -q-1) (p := -q-1/2) (by push_cast; linarith)
        (by push_cast; linarith)]
  push_cast
  rfl

lemma bell_zero {m q : ℤ} {X : C} (hx : P.High (-m-1) X) (l : m < q) :
    P.r (bell q) X = 0 :=
  P.ge_iff_r.mp (ge_phase h hx) _ (by
    have : (m:ℝ) + 1 ≤ q := by exact_mod_cast l
    unfold bell
    linarith)

lemma lower_vanish (m : ℤ) (X : ℕ → C) (bound : ∀ i, P.High (-m-1) (X i))
    (small : ∀ q, Tendsto (fun i => P.r (bell q) (X i)) atTop (𝓝 0)) (p : ℝ) :
    Tendsto (fun i => P.mass (P.lower p (X i))) atTop (𝓝 0) := by
  have all (n : ℕ) : Tendsto (fun i => P.mass (P.lower (-m-1+n) (X i))) atTop (𝓝 0) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      exact tendsto_const_nhds.congr (fun i =>
        (P.mass_eq_zero_iff.mpr (P.lower_zero (bound i))).symm)
    | succ n ih =>
      have a := (small (m-n)).add ih
      rw [add_zero] at a
      refine a.congr (fun i => ?_)
      rw [bell_measure h]
      push_cast
      rw [show -(m - (n:ℝ)) - 1 = -m - 1 + n by ring, sub_add_cancel,
        show -(m - (n:ℝ)) = -m - 1 + (n+1) by ring]
  obtain ⟨n,e⟩ := exists_nat_gt (p+m+1)
  exact squeeze_zero (fun i => P.mass_nonneg _) (fun i => P.monotone_mass_lower _ (by linarith))
    (all n)

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
