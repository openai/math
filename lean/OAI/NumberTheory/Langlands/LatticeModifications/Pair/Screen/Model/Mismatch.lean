module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Screen.Sees
import OAI.NumberTheory.Langlands.Tail
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Comparing a phase cut with a box cut

The error is controlled by positive-phase evaluations on the right box
of the low part from the left box cut. Only finitely many terms are
needed with an explicit bound.

This permits a negligible localization proof of recognition without
requiring localization of projector categories or prices there.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Screen.Model

open _root_.CategoryTheory

variable {C : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]
  {s : Format} {R : Screen s C E} {P : Price C}
  {X U V H L : C}


private lemma sum_bound {A : C} {f : AF C.ac E} {d : ℕ}
    (co : f.Cohom) (bound : Below f d V)
    (t : C.ext U V A) (high : Above f 1 U) (low : Below f 0 A) :
    total f U ≤ ∑ j ∈ Finset.Icc (-(d:ℤ)) (-1), len E (obs f V j) := by
  have le (j : ℤ) (hj : j < 0) : len E (obs f U j) ≤ len E (obs f V j) := by
    obtain ⟨m,hm⟩ := co.obs_monic t j (low _ (by exact_mod_cast (by omega : (0:ℤ) < -(j-1))))
    exact (len E).monic_le hm
  have supp : Function.support (fun j => len E (obs f U j)) ⊆
      (Finset.Icc (-(d:ℤ)) (-1) : Finset ℤ) := by
    intro j hj
    have hj' : j ≤ -1 := by
      by_contra h
      exact hj ((len E).isZero (high j (by exact_mod_cast (by omega : -j < 1))))
    refine Finset.mem_Icc.mpr ⟨?_, hj'⟩
    by_contra h
    have z := bound j (by exact_mod_cast (by omega : (d:ℤ) < -j))
    exact hj (le_antisymm ((le j (by omega)).trans ((len E).isZero z).le) ((len E).nonneg _))
  rw [total, finsum_eq_sum_of_support_subset _ supp]
  exact Finset.sum_le_sum fun _ hj => le _ (by have := (Finset.mem_Icc.mp hj).2; omega)

/-- Comparison error for V. -/
noncomputable def debt (R : Screen s C E) (V : C) : ℝ :=
  100 * (s.K * ∑ j ∈ Finset.Icc (-((2*s.depth : ℕ) : ℤ)) (-1),
    len E (obs (R.view s.right) V j))

lemma debt_zero (hv : R.Pos V) : debt R V = 0 := by
  rw [debt, Finset.sum_eq_zero, mul_zero, mul_zero]
  exact fun _ hj => (len E).isZero (hv.down _ _ (by have := (Finset.mem_Icc.mp hj).2; omega))

/-- Compare a phase cut (allowing looseness from projection) with a
left-box cut. W measures the mismatch. -/
lemma mismatch (m : R.Model P) (ok : s.Ok)
    (t : C.ext U X V)
    (hu : Above (R.view s.box) 1 U)
    (hv : Below (R.view s.box) 0 V)
    (s' : C.ext H X L) (hh : P.High (3/100) H) (hl : P.Low (97/100) L) :
    ∃ W, C.ext U H W ∧ C.ext W V L ∧ P.mass W ≤ debt R V := by
  obtain ⟨f,_,t⟩ := t
  obtain ⟨a,_,s'⟩ := s'
  have hi : P.High (97/100) U := m.box.above hu (by norm_num)
  obtain ⟨k, rfl⟩ := P.lift s' hl hi f
  obtain ⟨W,_,r⟩ := C.cone k
  have e := r.oct_ext s' t
  refine ⟨W, r.ext, e, ?_⟩
  have high := P.high_right r.ext hh hi (by norm_num)
  have low : P.Low (1/100) (C.shift L (-1)) := P.low_shift (C.shift_neg_one _) hl (by norm_num)
  obtain ⟨B, D, cut, hb, hd⟩ := m.right_trunc V 1
  norm_num at hb hd
  have ld : P.Low (1/100) D := by simpa using m.right.below hd
  apply le_trans (b := 100 * P.mass B)
  · rw [show (100:ℝ) = tailConst (1/100) by norm_num [tailConst, min_def]]
    apply tailConst_bound (by norm_num) (P.mass_nonneg _)
    intro d d₀ dδ d₁
    calc
      _ ≤ P.tailUp (1/100) W := P.tailUp_large d₀ d₁ (P.high_ge (P.high_mono high (by linarith)))
      _ ≤ _ := P.tailUp_triangle _ (e.rot' (C.shift_neg_one _))
      _ = _ := by rw [P.tailUp_low low, zero_add]
      _ ≤ _ := P.tailUp_triangle _ cut
      _ ≤ _ := by rw [P.tailUp_low ld, add_zero]; exact P.tailUp_le ..
  · have bnd := (m.forward s.right).below (m.box.below hv)
    have le := sum_bound (d := 2*s.depth) (m.cohom _)
      (bnd.mono (by push_cast; linarith)) cut hb hd
    exact mul_le_mul_of_nonneg_left ((m.right.cost B).trans
      (mul_le_mul_of_nonneg_left le ok.cost.le)) (by norm_num)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Screen.Model
