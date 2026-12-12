module

public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Lifting
public import OAI.NumberTheory.Transcendence.Schanuel.Register.RoundingLaws
import OAI.NumberTheory.Transcendence.Schanuel.Microstates.ShearBound
import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Unitary
import OAI.NumberTheory.Transcendence.Schanuel.Register.ProductSteps
import OAI.NumberTheory.Transcendence.Schanuel.Growth.Contractions

/-!
# Sources of liftability

For the low test criterion, use the finite test to obtain a displacement
radius for the scalar minimax principle; the resulting Maxwell states
are then still paired to the plate. Special case of a cold test gives
marker.
-/

@[expose] public noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter
open scoped Alphabet

namespace Microstates

open FullRegister

section
variable [StateSpace.Facts] [Ready] [GLAction]

theorem Tests.maxwell {d : Microstates} {n : ℕ} {a : d.A (Line n)} {B : ℝ}
    (ht : d.Tests a B) (hc : d.Capped a) (x : d.Pad Unit) :
    ∃ y, Maxwell y ∧ dist x y ^ 2 ≤
      (3 * (B + 132 * (d.hi - d.lo) + 4 * dist x.val (d.embed (d.addTop a)))) ^ 2 := by
  apply d.exists_maxwell
  intro J _ _ g hg
  refine (pow_le_pow_left₀ dist_nonneg (ht.dist_tensorFamily hc x hg) 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Nat.card_eq_fintype_card, mul_comm]

private theorem any_maxwell (d : Microstates) (α : Type) [Finite α] :
    ∃ x : d.Pad α, Maxwell x := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (d.Pad Unit))
  obtain ⟨y,hy,_⟩ := (d.tests_cold (n := 0)).maxwell (d.caps_cold _) x
  exact ⟨d.tensorScalars (fun _ => y), (maxwell_tensorScalars_iff _).mpr fun _ => hy⟩

variable [RepDistance] {ι : Type}

private theorem liftable {M : DigitScale ι} {x : FullRegister M Unit} (hb : LimitState.Band 0 1 x)
    (a : StateFamily M.toScaledFamily fun i => Line (M.N i))
    (ha : StateFamily.Caps 0 1 a) (hs : StateFamily.sq x.rep (M.addHot a) = 0)
    (hu : M.Tested a) : Liftable x := by
  obtain ⟨z, hz⟩ := exists_pairs hb
  obtain ⟨b, hf, ht⟩ := hu.uniform
  let r := fun i => 3 * (b i + 132 * (1 - 0) + 4 * dist (z i).val (M.inset i (M.addHot a i)))
  have hr : M.toScale.Negligible r := ((hf.add (Scale.negligible_const M.weight_tendsto _)).add
    (((pairs_iff_of_sq hs).mp hz).const_mul _)).const_mul _
  have this (i) : ∃ y, Maxwell y ∧
      ((M.microstates i).Tests (a i) (b i) ∧ (M.microstates i).Capped (a i) →
        dist (z i) y ^ 2 ≤ r i ^ 2) := by
    classical
    by_cases h : (M.microstates i).Tests (a i) (b i) ∧ (M.microstates i).Capped (a i)
    · obtain ⟨y, hy, he⟩ := h.1.maxwell h.2 (z i)
      exact ⟨y, hy, fun _ => he⟩
    · obtain ⟨y, hy⟩ := any_maxwell (M.microstates i) Unit
      exact ⟨y, hy, fun t => (h t).elim⟩
  choose y hy h using this
  refine ⟨y, hz.of_negligible (hr.mono_sq ?_), hy⟩
  exact (ht.and ha).mono h

variable [DigitScale.Facts] (M : DigitScale ι)

private theorem scalar_marker :
    Liftable (marker M Unit) := by
  refine liftable (band_marker M Unit) _ (.of_forall fun i => (M.microstates i).caps_cold _) ?_
    M.tested_cold
  let e (i : ι) := ComplexDigits.chart (n := M.width i) (M.N i) (M.N i) rfl Unit
  have he : M.toScaledFamily.QuasiAdditiveEquiv e := M.qiso_chart M.width M.N M.N (fun _ => rfl) Unit
  rw [← StateFamily.sq_run e]
  apply (marker ..).represents.close_run he
  let anchor := StateFamily.anchor M.toScaledFamily (fun i => ComplexDigits (M.N i) Unit)
  have h : StateFamily.run e (M.addHot fun i => (M.microstates i).cold _) =
      StateFamily.pack (anchor 0) (anchor 1) := by
    funext i
    simp only [StateFamily.run, e, DigitScale.addHot, addTop, splice, cold, StateSpace.run_anchor]
    exact Circuit.run_inv (X := (M.arena i).S) (e i).symm _
  erw [h, marker_split M Unit]
  exact (StateFamily.represents_anchor ..).pack (StateFamily.represents_anchor ..)

private theorem all_marker (α : Type) [Finite α] : Liftable (marker M α) := by
  obtain ⟨z, hz, hm⟩ := scalar_marker M
  rw [← lineup_marker]
  exact ⟨_, Pairs.lineup (fun _ => hz), fun _ => (maxwell_tensorScalars_iff _).mpr fun _ => hm _⟩

end

theorem Seed.of_estimates [DigitScale.Facts] [GLAction] [RepDistance] : Seed where
  any_maxwell := Microstates.any_maxwell
  tested := liftable
  mark := all_marker

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel
