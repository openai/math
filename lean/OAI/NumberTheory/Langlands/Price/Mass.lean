module

public import OAI.NumberTheory.Langlands.Price.D
public import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.PhaseLaw

/-!
# Triangle inequality for mass

We use the sine transforms and their integral, like P4 windows:measure.
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Limits MeasureTheory
open scoped Real

variable {C : TriCat} (P : Price C) {A X B : C} {p d : ℝ}

lemma r_le_mass (p : ℝ) (X : C) : P.r p X ≤ P.mass X := (P.phaseLaw X).r_le p

lemma abs_r_sub_le (p q : ℝ) (X : C) :
    |P.r p X - P.r q X| ≤ π * |p - q| * P.mass X :=
  (P.phaseLaw X).abs_r_sub_le ..

lemma continuous_r (X : C) : Continuous (fun p => P.r p X) := (P.phaseLaw X).continuous_r

lemma ge_iff_r : P.Ge p X ↔ ∀ q, q + 1 < p → P.r q X = 0 :=
  P.ge_iff_ae.trans (P.phaseLaw X).ge_iff

lemma low_iff_r : P.Low p X ↔ ∀ q, p < q → P.r q X = 0 :=
  P.low_iff_ae.trans (P.phaseLaw X).le_iff

lemma cos_mul_mass_le (hd : d ≤ 1) (h : P.Icc (p - d) (p + d) X) :
    Real.cos (π * d) * P.mass X ≤ turnRe p (P.Z X) :=
  (P.phaseLaw X).cos_mul_mass_le hd (P.ae_Icc h)

lemma norm_Z_sub_le (h : P.Icc (p - d) (p + d) X) :
    ‖P.Z X - P.mass X • ray p‖ ≤ π * d * P.mass X :=
  (P.phaseLaw X).norm_sub_mass_smul (P.ae_Icc h)

lemma Z_pure (h : P.Icc p p X) : P.Z X = P.mass X • ray p := by
  simpa [sub_eq_zero] using P.norm_Z_sub_le (d := 0) (p := p) (X := X) (by simpa)

lemma mass_le_of_r_le {E : TriCat} {Q : Price E} {Y : E}
    (h : ∀ p, P.r p X ≤ Q.r p Y) : P.mass X ≤ Q.mass Y := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2 / π)
  rw [mul_comm (P.mass _), mul_comm (Q.mass _), ← integral_r, ← integral_r]
  exact integral_mono (P.integrable_r X) (Q.integrable_r Y) h

lemma mass_eq_of_r_eq {E : TriCat} {Q : Price E} {Y : E}
    (h : ∀ p, P.r p X = Q.r p Y) : P.mass X = Q.mass Y :=
  le_antisymm (P.mass_le_of_r_le fun p => (h p).le) (Q.mass_le_of_r_le fun p => (h p).ge)

lemma mass_add_of_r_add (h : ∀ p, P.r p X = P.r p A + P.r p B) :
    P.mass X = P.mass A + P.mass B := by
  apply mul_left_cancel₀ (by positivity : 2 / π ≠ 0)
  rw [mul_add, ← integral_r, ← integral_r, ← integral_r,
    ← integral_add (P.integrable_r A) (P.integrable_r B)]
  exact integral_congr_ae (Filter.Eventually.of_forall h)

lemma mass_triangle (t : C.ext A X B) : P.mass X ≤ P.mass A + P.mass B := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 / π)
  rw [mul_add, ← integral_r, ← integral_r, ← integral_r,
    ← integral_add (P.integrable_r A) (P.integrable_r B)]
  exact integral_mono (P.integrable_r X) ((P.integrable_r A).add (P.integrable_r B))
    fun p => P.r_triangle p t

lemma mass_triangle_left (t : C.ext A X B) : P.mass A ≤ P.mass X + P.mass B := by
  obtain ⟨L, s⟩ := C.exists_loop B
  rw [P.mass_susp s, add_comm]
  exact P.mass_triangle (t.rot' s)

lemma mass_triangle_right (t : C.ext A X B) : P.mass B ≤ P.mass A + P.mass X := by
  obtain ⟨S, s⟩ := C.exists_susp A
  rw [← P.mass_susp s, add_comm]
  exact P.mass_triangle (t.rot s)

lemma abs_mass_sub_left (t : C.ext A X B) : |P.mass X - P.mass A| ≤ P.mass B := by
  rw [abs_le]
  constructor <;> linarith [P.mass_triangle t, P.mass_triangle_left t]

lemma abs_mass_sub_right (t : C.ext A X B) : |P.mass X - P.mass B| ≤ P.mass A := by
  rw [abs_le]
  constructor <;> linarith [P.mass_triangle t, P.mass_triangle_right t]

lemma r_triangle_left (p : ℝ) (t : C.ext A X B) :
    P.r p A ≤ P.r p X + P.r (p + 1) B := by
  obtain ⟨L, s⟩ := C.exists_loop B
  rw [P.r_susp s, add_comm]
  exact P.r_triangle p (t.rot' s)

lemma r_triangle_right (p : ℝ) (t : C.ext A X B) :
    P.r p B ≤ P.r (p - 1) A + P.r p X := by
  obtain ⟨S, s⟩ := C.exists_susp A
  rw [← P.r_susp s, sub_add_cancel, add_comm]
  exact P.r_triangle p (t.rot s)

lemma abs_r_sub_left (p : ℝ) (t : C.ext A X B) :
    |P.r p X - P.r p A| ≤ P.mass B := by
  rw [abs_le]
  constructor
  · linarith [P.r_triangle_left p t, P.r_le_mass (p + 1) B]
  · linarith [P.r_triangle p t, P.r_le_mass p B]

lemma abs_r_sub_right (p : ℝ) (t : C.ext A X B) :
    |P.r p X - P.r p B| ≤ P.mass A := by
  rw [abs_le]
  constructor
  · linarith [P.r_triangle_right p t, P.r_le_mass (p - 1) A]
  · linarith [P.r_triangle p t, P.r_le_mass p A]

end OAI.NumberTheory.Langlands.Price
