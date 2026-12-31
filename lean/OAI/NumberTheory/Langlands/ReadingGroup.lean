module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading.ReadingBasic
public import OAI.NumberTheory.Langlands.Digit.Row
import OAI.NumberTheory.Langlands.Digit.DABasic

/-!
# Readings from digit groups

In particular `Row.reading`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading

open Digit

variable (p : ℕ) [Fact p.Prime] {X : Type} [Finite X] (D : Type) [AddCommGroup D]

/-- Reading a DA-valued observable (standard lattice filtration). -/
def da (y : X → DA p D) : Reading p X where
  ball t := (shift t (std p _)).comap ((inc p _).comp (Reading.combine p y))
  weight := Real.log (Nat.card D) / logP p

lemma cyclic_ball (k : ℕ) (a : AinfC p) (t : ℝ) :
    inc p _ (DA.ofCoeff p k a) ∈ shift t (std p _) ↔
      a ∈ slice p ((p : AinfC p)^k) t := by
  rcases le_total t 0 with h|h
  · rw [slice_top _ _ h]
    exact iff_of_true (le_shift h ⟨_,rfl⟩) Submodule.mem_top
  rw [mem_shift, mem_slice]
  apply exists_congr; intro r
  exact and_congr_right fun hr => DA.ofCoeff_mem_qshift p ((depth_nonneg p).mp (h.trans hr)) k a

variable {p D}

lemma pull_da {Y : Type} [Finite Y] (y : Y → DA p D) (f : X → Y) :
    (da p D y).pull f = da p D (y ∘ f) := by
  unfold da; apply Reading.ext
  · funext
    simp only [pull_ball, ← Submodule.comap_comp, LinearMap.comp_assoc, combine_gather]
  rfl

lemma mem_da {y : X → DA p D} {t : ℝ} {z : X → AinfC p} :
    z ∈ (da p D y).ball t ↔ inc p _ (combine p y z) ∈ shift t (std p _) := Iff.rfl

lemma da_digit {k : ℕ} {y : X → DA p (ZMod (p^k))} {v : X → AinfC p}
    (h : ∀ i, DA.ofCoeff p k (v i) = y i) :
    da p _ y = digit k v := by
  apply Reading.ext
  · classical
    have h' : combine p y = (DA.ofCoeff p k).comp (combine p v) := by
      exact linear_ext (by simp [h])
    funext; apply Submodule.ext; intro
    rw [mem_da, mem_digit, h', LinearMap.comp_apply, cyclic_ball]
  change Real.log (Nat.card (ZMod (p^k))) / logP p = _
  rw [Nat.card_eq_fintype_card, ZMod.card, Nat.cast_pow, Real.log_pow]
  exact mul_div_cancel_right₀ _ (logP_pos p).ne'

lemma valid_da_digit {k : ℕ} (y : X → DA p (ZMod (p^k))) : (da p _ y).Valid := by
  choose v h using fun i => DA.ofCoeff_surjective p k (y i)
  rw [da_digit h]; exact valid_digit ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading

namespace OAI.NumberTheory.Langlands.Digit.Row

open ArithmeticIntersections.Measurements Reading

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D] [Finite D]

/-- Reading a row, ignoring its depth. -/
def reading (r : Row p D) : Reading p D :=
  Reading.da p _ (fun i => r.f (DA.ι p i))

lemma reading_digit (r : Row p D) {v : D → AinfC p}
    (h : ∀ i, DA.ofCoeff p r.k (v i) = r.f (DA.ι p i)) :
    r.reading = digit r.k v := da_digit h

lemma valid_reading (r : Row p D) : r.reading.Valid := valid_da_digit ..

lemma reading_weight (r : Row p D) : r.reading.weight = r.k := by
  choose v h using fun i => DA.ofCoeff_surjective p r.k (r.f (DA.ι p i))
  rw [r.reading_digit h]; rfl

lemma mem_reading (r : Row p D) (t : ℝ) (z : D → AinfC p) :
    z ∈ r.reading.ball t ↔
      locMap r.f (inc p _ (combine p (DA.ι p) z)) ∈ shift t (std p _) := by
  classical
  have h : combine p (fun i => r.f (DA.ι p i)) = r.f.comp (combine p (DA.ι p)) := by
    exact linear_ext (by simp)
  rw [reading, mem_da, h, locMap_inc, LinearMap.comp_apply]

end OAI.NumberTheory.Langlands.Digit.Row
