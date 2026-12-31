module

public import OAI.NumberTheory.Langlands.LatticeModifications.Schedule.Relative
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Units at different references

Alignment lemma on the units themselves (`force:dA` in Paper 4).
In each occupied slot, using a reference r instead of zero
scales the unit by the volume at r. Even the boost tie-breaker
scales; no eventual separation of chip speeds needed.
Also for schedules giving the same displacement of relative colors.

Used to check interpretations. E.g., Exchange: if gauges per unit
(using zero reference) are then divided by the station reference
volume per occupied slot, those are in the units at the station
references. Thus also in stay schedule units in the displacement
case (at site terrain, on the face).
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

private lemma gear_scale {T : Type*} (q : Gears) (d : ℕ)
    {A : Finset T} (hn : A.Nonempty)
    {s t : T → ℝ} {v : ℝ} (hv : 0 < v)
    (h : ∀ b ∈ A, s b = v * t b) (x : T → Chip) (m : T → Micro) :
    q.unit d A s x m = v * q.unit d A t x m := by
  let f (r : T → ℝ) (b : T) := toLex ((x b).speed (m b), q.boost d (r b) (x b) (m b))
  let g (p : Lex (ℝ × ℝ)) := toLex ((ofLex p).1, v * (ofLex p).2)
  have hg : Monotone g := by
    intro a b hab
    rw [Prod.Lex.le_iff] at hab ⊢
    exact hab.imp id fun ⟨h₁, h₂⟩ => ⟨h₁, mul_le_mul_of_nonneg_left h₂ hv.le⟩
  have he : A.sup' hn (f s) = g (A.sup' hn (f t)) := by
    rw [Finset.apply_sup'_eq_sup'_comp hn g hg.map_sup]
    apply Finset.sup'_congr hn rfl
    intro b hb
    simp only [Function.comp_apply, f, g, Gears.boost, h b hb, mul_assoc]
    rfl
  rw [Gears.unit, Gears.unit, dite_eq_left hn, dite_eq_left hn]
  rw [he]
  exact mul_assoc _ _ _

namespace Badges

variable (A : Badges) (q : Gears) (x : Badge → Chip) (m : Badge → Micro)

lemma unit_of_displacement (s t : Schedule c) (r : Leg → ℝ)
    (disp : ∀ b ∈ A, t.relative b.col - s.relative b.col = c.shift r 0) :
    A.unit q s x m = (c.vol r) ^ A.slots.card * A.unit q t x m := by
  unfold unit
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => gear_scale _ _ ?_ (c.vol_pos r) ?_ _ _
  · obtain ⟨b, hb, e⟩ := Finset.mem_image.mp hi
    exact ⟨b, mem_atSlot.mpr ⟨hb, e⟩⟩
  · intro b hb
    rw [← div_eq_iff (t.ratio_pos b).ne', Schedule.ratio_compare, disp b (mem_atSlot.mp hb).1,
      c.onsetProd_shift, c.onsetProd_zero, one_div, inv_inv]

lemma unit_at_reference (t : Schedule c) (zero_ref : t.reference = 0) (r : Leg → ℝ) :
    A.unit q { t with reference := fun _ => r } x m =
      (c.vol r) ^ A.slots.card * A.unit q t x m := by
  apply unit_of_displacement
  intro b _
  ext j
  simp [Schedule.relative, ClockData.shift, zero_ref, c.extend_neg]

end Badges
end OAI.NumberTheory.Langlands.LatticeModifications
