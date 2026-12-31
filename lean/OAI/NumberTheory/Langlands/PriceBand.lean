module
public import OAI.NumberTheory.Langlands.BandDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import all OAI.NumberTheory.Langlands.BandDef
import OAI.NumberTheory.Langlands.Price.Tangent

public section

namespace OAI.NumberTheory.Langlands
open CategoryTheory Limits

namespace TriCat.Layers

variable {C D : TriCat} {A B X : C} {m n : Multiset C}

lemma single (A : C) : C.Layers A {A} :=
  step (C.id₂ A).ext (nil (isZero_zero _))

lemma of_iso (g : C.Layers A m) (e : A ≅ X) : C.Layers X m := by
  cases g with
  | nil h => exact nil (h.of_iso e.symm)
  | step t g => exact step (t.of_iso (.refl _) e (.refl _)) g

lemma splice (t : C.ext A X B) (g : C.Layers A m) (h : C.Layers B n) :
    C.Layers X (m + n) := by
  induction h generalizing X with
  | nil z => simpa only [add_zero] using g.of_iso (t.iso₁ z).some
  | step k _ ih =>
    obtain ⟨_, h, h'⟩ := t.assoc' k
    rw [Multiset.add_cons]
    exact step h (ih h')

lemma map {F : C ⥤ D} (g : C.Layers X m) (h : TriCat.Exact F) :
    D.Layers (F.obj X) (m.map F.obj) := by
  induction g with
  | nil z => simpa using nil (h.isZero z)
  | step t _ ih => simpa using step (t.map h) ih

end TriCat.Layers

namespace Price

variable {C : TriCat.{0}} {P : Price C}
  {E : Type*} [NormedAddCommGroup E]
  {W : C → E} {K : ℝ}

lemma Capped.bdd (H : P.Capped W K) : P.BddCharge W :=
  ⟨H.charge, K, H.nn, H.bound⟩

lemma Capped.upper (H : P.Capped W K) (X : C) (p : ℝ) :
    ‖W (P.upper p X)‖ ≤ K * P.mass X :=
  le_trans (H.bound _) (mul_le_mul_of_nonneg_left (P.mass_upper_le p X) H.nn)

open MeasureTheory in
lemma Capped.int (H : P.Capped W K) (X : C) {a b : ℝ} :
    IntervalIntegrable (fun p => W (P.upper p X)) volume a b := by
  exact (intervalIntegrable_const (c := K * P.mass X)).mono_fun
    (H.bdd.upper_stronglyMeasurable X).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => le_trans (H.upper X _) (le_abs_self _))

variable [NormedSpace ℝ E]

lemma bandHigh_eq (P : Price C) (W : C → E) (a b : ℝ) (X : C) :
    P.bandHigh W a b X = ∫ t in a..b, W (P.upper t X) := by
  unfold bandHigh; rfl

lemma Capped.bandHigh_le (H : P.Capped W K) (a b : ℝ) (X : C) :
    ‖P.bandHigh W a b X‖ ≤ K * P.mass X * |b-a| :=
  intervalIntegral.norm_integral_le_of_norm_le_const (fun p _ => H.upper X p)

lemma Capped.bandHigh_add (H : P.Capped W K) (a b c : ℝ) (X : C) :
    P.bandHigh W a b X + P.bandHigh W b c X = P.bandHigh W a c X :=
  intervalIntegral.integral_add_adjacent_intervals (H.int X) (H.int X)

lemma bandHigh_iso (P : Price C) (hw : IsCharge W) (a b : ℝ) {X Y : C} (e : X ≅ Y) :
    P.bandHigh W a b X = P.bandHigh W a b Y :=
  intervalIntegral.integral_congr (fun p _ => hw.iso (P.upper_iso p e).some)

lemma bandHigh_low (P : Price C) (hw : IsCharge W) {a b : ℝ} (ab : a ≤ b)
    {X} (h : P.Low a X) : P.bandHigh W a b X = 0 := by
  calc
    _ = ∫ _ in a..b, (0:E) := by
      refine intervalIntegral.integral_congr ?_
      rw [Set.uIcc_of_le ab]
      exact fun p hp => hw.isZero (P.upper_zero (P.low_mono h hp.1))
    _ = 0 := intervalIntegral.integral_zero

lemma bandHigh_high (P : Price C) [CompleteSpace E] (hw : IsCharge W) {a b : ℝ} (ab : a ≤ b)
    {X} (h : P.High b X) : P.bandHigh W a b X = (b - a) • W X := by
  rw [← intervalIntegral.integral_const]
  refine intervalIntegral.integral_congr ?_
  rw [Set.uIcc_of_le ab]
  exact fun p hp => hw.iso (P.upper_high_iso (P.high_mono h hp.2)).some

end Price
end OAI.NumberTheory.Langlands
