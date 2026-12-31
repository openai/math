module

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Climb

/-!
# Supplying custom displacement sides

For a finite family (the chips in a word).
Given a side prescription shrinking in the mesh range,
and a positive normalization (for changing chart), get radius
schedules with exactly the desired normalized sides for M large.
And **all** vanishing side ratios in the family are respected,
with margin. Use in `Word`, `Run.fixed_valid`.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
open Filter Real
open scoped Topology

local notation "q" => comap Micro.M atTop

private lemma room {c : ℝ} (h : 0 < c) :
    ∀ᶠ m in q, exp (-(m.lg ^ (7.51 : ℝ))) ≤ c * exp (-(m.lg ^ (7.5 : ℝ))) := by
  have t : Tendsto Micro.lg q atTop := tendsto_log_atTop.comp tendsto_comap
  have s : Tendsto (fun m => m.lg ^ (7.5 : ℝ)) q atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp t
  have w : Tendsto (fun m => m.lg ^ ((7.51 : ℝ) - 7.5)) q atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp t
  filter_upwards [s.eventually (eventually_ge_atTop (-log c)),
    w.eventually (eventually_ge_atTop 2)] with m hm hi
  rw [rpow_sub m.lg_pos] at hi
  have a := (le_div_iff₀ (by positivity)).mp hi
  rw [← exp_log h, ← exp_add]
  exact exp_le_exp.mpr (by linarith)

variable {J : Type} [Fintype J]

public lemma has_schedule (w : J → Micro → ℝ)
    (small : ∀ j, Tendsto (w j) q (𝓝 0))
    (mesh : ∀ j, ∀ᶠ m in q, exp (-(m.lg ^ (7.5 : ℝ))) ≤ w j m)
    (chart : J → CubeStyle) (c : J → ℝ) (pos : ∀ j, 0 < c j) :
    ∃ r : J → RadiusSchedule, (∀ j, (r j).style = chart j) ∧
      (∀ j, ∀ᶠ m in q, (r j).side m = c j * w j m) ∧
      ∀ j k, Tendsto (fun m => w j m / w k m) q (𝓝 0) →
        Tendsto (fun m => (r j).side m / ((r k).side m * (r k).eta m)) q (𝓝 0) := by
  classical
  have lim j : Tendsto (fun m => c j * w j m) q (𝓝 0) := by
    simpa using (small j).const_mul (c j)
  let side j (m : Micro) := max (exp (-(m.lg ^ (7.51 : ℝ)))) (min (c j * w j m) 1)
  have eq j : ∀ᶠ m in q, side j m = c j * w j m := by
    filter_upwards [room (pos j), mesh j, (lim j).eventually (ge_mem_nhds one_pos)] with m h a b
    unfold side
    rw [min_eq_left b, max_eq_right]
    exact h.trans (mul_le_mul_of_nonneg_left a (pos j).le)
  let L := {d : J × J // Tendsto (fun m => w d.1 m / w d.2 m) q (𝓝 0)}
  let v : J ⊕ L → Micro → ℝ := Sum.elim side fun d m => side d.1.1 m / side d.1.2 m
  have nn j m : 0 ≤ side j m := (exp_pos _).le.trans (le_max_left ..)
  have n : ∀ j m, 0 ≤ v j m := by
    rintro (j|j) m
    · exact nn ..
    · exact div_nonneg (nn ..) (nn ..)
  have t : ∀ j, Tendsto (v j) q (𝓝 0) := by
    rintro (j|⟨⟨j,k⟩,h⟩)
    · exact (lim j).congr' ((eq j).mono fun _ h => h.symm)
    · change Tendsto (fun m => w j m / w k m) _ _ at h
      have ht := h.const_mul (c j / c k)
      rw [mul_zero] at ht
      refine ht.congr' ?_
      filter_upwards [eq j, eq k] with m e f
      change _ = side j m / side k m
      rw [e,f,mul_div_mul_comm]
  obtain ⟨eta,lo,hi,little,margin⟩ := choose_margin v n t
  let r j : RadiusSchedule :=
    { side := side j
      style := chart j
      eta := eta
      lower := fun _ => le_max_left ..
      upper := fun _ => max_le
        (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
        (min_le_right ..)
      eta_lower := lo
      eta_upper := hi
      small := little
      thin := margin (.inl j) }
  refine ⟨r, fun _ => rfl, eq, fun j k h => ?_⟩
  simp only [← div_div]
  exact margin (.inr ⟨⟨j,k⟩,h⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
