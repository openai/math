module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Tail
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Model.Label
import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Gap

/-!
# Gap principle for the Gauss norm

Using finite tests from Laurent approximation, we can apply the
gap principle to the norm of a good tail period, even on a
single branch.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open ArithmeticGeometry.Langlands.FF _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime]

namespace Tail

open ArithmeticGeometry.Langlands

variable [Theory] [WittData] {c : ℕ} {f : Tube p → Tail p}

private lemma tests (hf : (tube p c).core.Good f) {r : ℝ} (hr : 0 < r) :
    ∃ (I : Finset ℤ) (A : I → Tube p → Cp p),
      (∀ i, Approx c (A i)) ∧
      ∀ y d, r ≤ d → (‖f y‖ ≤ d ↔ ∀ i : I, ‖A i y‖ ≤ (p:ℝ)^(i : ℤ) * d) := by
  obtain ⟨Z, hZ⟩ := laurent hf hr
  obtain ⟨l, hl⟩ := Z.eventually_digit_zero
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / r) hp
  refine ⟨Finset.Ico l n, fun i y => (ev c y (Z.digit i)).val.sharp, fun _ => approx _, ?_⟩
  intro y d hd
  have h := (hZ y).trans hd
  trans ‖curve p (Laurent.map (ev c y) Z)‖ ≤ d
  · rw [← dist_zero_right, ← dist_zero_right (curve p _)]
    exact ⟨pull_close h, bridge h⟩
  rw [curve_le]
  simp only [Laurent.digit_map, Tilt.norm_sharp]
  refine ⟨fun k i => k i, fun k i => ?_⟩
  rcases lt_or_ge i l with hi|hi
  · rw [hl i hi, map_zero, norm_zero]
    exact mul_nonneg (zpow_pos (FF.p_pos p) i).le (hr.le.trans hd)
  rcases lt_or_ge i n with h'|h'
  · exact k ⟨i, Finset.mem_Ico.mpr ⟨hi, h'⟩⟩
  refine le_trans (ev c y (Z.digit i)).prop ?_
  rw [← zpow_natCast, div_lt_iff₀ hr] at hn
  exact hn.le.trans (by gcongr; exact hp.le)

open scoped Classical in
lemma norm_gap [LocalInput p] (hf : (tube p c).core.Good f)
    {m : Model p} {k : ℕ} (hc : c ≤ k) (hm : m.Good k)
    {l u : ℝ} (hl : 0 < l) (hu : l < u)
    (y : Tube p) (hy : k ≤ y.h)
    (hgap : ∀ z : Tube p, z.h = y.h → ‖f z‖ ≤ u → ‖f z‖ ≤ l)
    (cross : ∀ g, m.label (Tube.cross y.deep g) = m.label y →
      ‖f (Tube.cross y.deep g)‖ ≤ l) :
    ‖f y‖ ≤ l := by
  obtain ⟨I, A, hA, test⟩ := tests hf hl
  let B (i : I) (z) := (if m.label z = m.label y then 1 else 0) * A i z
  have hB (i) : Approx k (B i) := (hm _).mul ((hA i).mono hc)
  let box (d : ℝ) (i : I) := (p:ℝ)^(i : ℤ) * d
  have pos (i : I) : 0 < box l i := mul_pos (zpow_pos (FF.p_pos p) _) hl
  have lt (i : I) : box l i < box u i :=
    mul_lt_mul_of_pos_left hu (zpow_pos (FF.p_pos p) _)
  have crit (z) (d) (hd : l ≤ d) :
      (∀ i, ‖B i z‖ ≤ box d i) ↔ (m.label z = m.label y → ‖f z‖ ≤ d) := by
    by_cases e : m.label z = m.label y
    · simpa [B, box, e] using (test z d hd).symm
    · simp only [B, e, ite_false, zero_mul, norm_zero]
      exact iff_of_true (fun i =>
        mul_nonneg (zpow_pos (FF.p_pos p) _).le (hl.le.trans hd)) False.elim
  refine (crit y l le_rfl).mp (gap B hB pos lt y hy ?_ ?_) rfl
  · intro z hz h
    exact (crit z l le_rfl).mpr fun e =>
      hgap z hz ((crit z u hu.le).mp (fun i => (h i).le) e)
  · exact fun g => (crit _ l le_rfl).mpr (cross g)

end Tail
end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
