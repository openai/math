module

public import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.GenericBound
public import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.Normalization
import OAI.NumberTheory.Vojta.Unbounded.RadicalProperties
import OAI.NumberTheory.Vojta.Unbounded.RamificationMean

/-!
# Extracting one exceptional equation

Use a cofinal ultrafilter on

* a finite set of equations to avoid;
* a proposed cost coefficient as a function of rate.

If the theorem fails for *every* exceptional equation, we get
a violating generic sequence. Using all proposed functions ensures
`Cheap`, so we can test the generic bound, even if the rates of
violation are tending to 0. Cf. lines 4035ff.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.HigherAbc
open Filter MvPolynomial

private lemma absorb {H B Z ε : ℝ} (hε : 0 < ε)
    (h : H ≤ B + (ε / (1 + ε)) * H + Z) :
    H ≤ (1 + ε) * B + (1 + ε) * Z := by
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + ε by positivity)
  rw [mul_add, mul_add (1 + ε) B, ← mul_assoc (1 + ε) (_ / _) H,
    mul_div_cancel₀ ε (by positivity)] at hh
  linarith only [hh]

public lemma extract (generic : GenericBound) : NormalizedBound := by
  intro m ε hε b
  by_contra! bad
  let Tests := Finset {P : MvPolynomial (Fin m) ℚ // P ≠ 0}
  let R := Tests × (ℝ → ℝ)
  let Q (i : R) : MvPolynomial (Fin m) ℚ := ∏ P ∈ i.1, P.val
  have qnz i : Q i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun P _ => P.property
  choose r rpos hr using fun i => bad (Q i) (qnz i)
  choose F E f nf e ne alg deg a hs nz h0 avo viol using fun i => hr i (i.2 (r i))

  let u : Ultrafilter R := Ultrafilter.of atTop
  have tail (i : R) : ∀ᶠ j in u, i ≤ j := Ultrafilter.of_le _ (eventually_ge_atTop i)
  let H i := tupleHeight (a i)
  let goal i := (1 + ε) * (radical (a i) + charge (F i) (E i))
  have goal_nonneg i : 0 ≤ goal i :=
    mul_nonneg (by positivity) (add_nonneg (radical_nonneg _) (charge_nonneg _ _))
  have gap (c : ℝ → ℝ) : ∀ᶠ i in u, goal i + c (r i) * cost (r i) (F i) < H i := by
    filter_upwards [tail (∅, c)] with i hi
    refine lt_of_le_of_lt ?_ (viol i)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hi.2 _) (cost_pos _ _).le)
  have gap_const (c : ℝ) : ∀ᶠ i in u, goal i + c < H i := by
    filter_upwards [gap (fun _ => max c 0)] with i hi
    exact lt_of_le_of_lt (add_le_add le_rfl ((le_max_left c 0).trans
      (le_mul_of_one_le_right (le_max_right _ _) (one_le_cost (F i) (rpos i).le)))) hi
  have tend : Tendsto H u atTop := tendsto_atTop.mpr fun c =>
    (gap_const c).mono fun i hi => (le_add_of_nonneg_left (goal_nonneg i)).trans hi.le
  have cheap : NegligibleFieldCost u H F := ⟨r, rpos, fun c =>
    (gap c).mono fun i hi => (le_add_of_nonneg_left (goal_nonneg i)).trans hi.le⟩

  -- Every test eventually belongs to the finite set.
  have dens (P : MvPolynomial (Fin m) ℚ) (h : P ≠ 0) :
      ∀ᶠ i in u, aeval (a i ∘ Fin.succ ∘ Fin.castSucc) P ≠ 0 := by
    filter_upwards [tail ({⟨P, h⟩}, 0)] with i hi
    have mem : (⟨P, h⟩ : {P : MvPolynomial (Fin m) ℚ // P ≠ 0}) ∈ i.1 :=
      hi.1 (Finset.mem_singleton_self _)
    have ok := avo i
    dsimp only [Q] at ok
    rw [map_prod] at ok
    exact Finset.prod_ne_zero_iff.mp ok _ mem
  have bound := generic u F E a ⟨b, deg⟩ hs nz h0 tend cheap dens (ε / (1 + ε)) (by positivity)
  obtain ⟨i, hi, g⟩ := (bound.and (gap_const ((1 + ε) * Real.log (m + 1)))).exists
  exact g.not_ge (absorb hε hi)

end OAI.NumberTheory.Vojta.Unbounded.HigherAbc
