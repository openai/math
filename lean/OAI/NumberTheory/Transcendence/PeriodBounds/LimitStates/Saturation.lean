module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Slope
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.PureOn

/-!
# Saturation ↔ chord

Valid even beyond local edges. The algebraic squared-distance pairing
avoids needing any integration for this, using just one test point.

Substantial adaptations of IteratedPeriods.SaturatedRegisterBand.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Obj

open Filter Set
open scoped Alphabet unitInterval

variable [Digit] {ι : Type*} {B : Batch ι}
variable [Arena.Facts]
variable {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

local notation "c" => anchor B X
local notation "A" => algebraMap ℝ (Ht B.U)

variable {l u : ℝ} {x y : Obj B X}

lemma D_shift_bounce (x y : Obj B X) (s : ℝ) :
    D (shift y (-s)) x = D y (shift x s) := by
  rw [← D_shift _ _ s]
  simp only [shift_shift, neg_add_cancel, shift_zero]

lemma geo_fits_low {g : ℝ} (h : x ≤ y) (k : y ≤ shift x g) (t : I) :
    geo x y t ≤ y ⊓ shift x (t * g) := by
  apply le_inf (geo_le h le_rfl t)
  simpa only [geo_shift, geo_self, mul_zero, zero_add] using
    geo_mono (show x ≤ shift x 0 by simp) k t

/-- ShearRoutes across any saturated increment. -/
lemma geo_saturated {g : ℝ} (p : 0 ≤ g) (h : x ≤ y) (k : y ≤ shift x g)
    (e : sq x y = A g * (y.length - x.length)) (t : I) :
    geo x y t = y ⊓ shift x (t * g) := by
  rcases p.eq_or_lt with p | p
  · rw [← p, shift_zero] at k
    rw [le_antisymm k h, ← p, mul_zero, shift_zero, geo_self, inf_idem]
  let s : ℝ := t * g
  let z := y ⊓ shift x s
  have s0 : 0 ≤ s := mul_nonneg t.2.1 p.le
  have s1 : s ≤ g := mul_le_of_le_one_left p.le t.2.2
  have xz : x ≤ z := le_inf h (le_shift _ s0)
  have zy : z ≤ y := inf_le_left
  have f : y ≤ shift z (g - s) := by
    unfold z
    rw [shift_inf, shift_shift, add_sub_cancel]
    exact le_inf (le_shift _ (by linarith)) k
  have above := geo_fits_low h k t
  have lo := sq_le_of_shift xz (show z ≤ shift x s from inf_le_right)
  have hi := sq_le_of_shift zy f
  have cut : sq x y = sq x z + sq z y + 2 * A s * D y z := sq_cut x y s
  have es : A s = A t * A g := map_mul ..
  rw [D_of_le xz, es] at lo
  rw [D_of_le zy, map_sub, es] at hi
  rw [D_of_le zy, es, e] at cut
  apply eq_of_length_le above
  rw [length_geo]
  have pg : 0 < A g := by simpa using algebraMap_strictMono (Ht B.U) p
  apply le_of_mul_le_mul_left _ pg
  linear_combination lo + hi + cut

/-- Defect below chord. -/
lemma D_below_chord {g : ℝ} (h : x ≤ y) (k : y ≤ shift x g) (t : I) :
    D (shift y (-(t * g))) x ≤ A (1 - t) * D y x := by
  have m := length_mono (geo_fits_low h k t)
  rw [length_geo] at m
  rw [D_shift_bounce, D_via_inf, D_of_le h, map_sub, map_one]
  linear_combination m

/-- One interior contact with chord implies saturation.
Use the square identity at the cut. -/
lemma saturated_of_chord_pt {g : ℝ} (h : x ≤ y) (k : y ≤ shift x g)
    (t : I) (t₀ : 0 < (t : ℝ)) (t₁ : (t : ℝ) < 1)
    (d : D (shift y (-(t * g))) x = A (1 - t) * D y x) :
    sq x y = A g * (y.length - x.length) := by
  have fit : geo x y t = y ⊓ shift x (t * g) := by
    apply eq_of_length_le (geo_fits_low h k t)
    rw [length_geo]
    rw [D_shift_bounce, D_via_inf, D_of_le h, map_sub, map_one] at d
    exact le_of_eq (by linear_combination -d)
  have cut := sq_cut x y (t * g)
  dsimp only at cut
  rw [← fit, sq_geo_right, sq_comm x (geo ..), sq_geo_left,
      D_of_le (geo_le h le_rfl t), length_geo, map_mul] at cut
  have t₀' : 0 < A t := by simpa using algebraMap_strictMono (Ht B.U) t₀
  have t₁' : 0 < 1 - A t := sub_pos.mpr (by simpa using algebraMap_strictMono (Ht B.U) t₁)
  have nz : 2 * A t * (1 - A t) ≠ 0 := by positivity
  apply mul_left_cancel₀ nz
  linear_combination cut

lemma saturated_iff_chord {g : ℝ} (p : 0 ≤ g) (h : x ≤ y) (k : y ≤ shift x g) :
    sq x y = A g * (y.length - x.length) ↔
      ∀ t : I, D (shift y (-(t * g))) x = A (1 - t) * D y x := by
  constructor
  · intro e t
    rw [D_shift_bounce, D_via_inf, ← geo_saturated p h k e, length_geo,
      D_of_le h, map_sub, map_one]
    ring
  · let t : I := ⟨1/2, by constructor <;> norm_num⟩
    intro d
    exact saturated_of_chord_pt h k t (by norm_num [t]) (by norm_num [t]) (d t)

/-- Common band fits width. -/
lemma Band.span (hx : Band l u x) (hy : Band l u y) : y ≤ Obj.shift x (u-l) := by
  exact hy.upper.trans (by simpa using shift_mono_left hx.lower (u-l))

lemma pureOn_iff_cold (hx : Band l u x) :
    PureOn l u x ↔ sq (c l) x = A (u-l) * (x.length - (c l).length) := by
  rw [saturated_iff_chord (sub_nonneg.mpr hx.ordered) hx.lower
    ((band_anchor B X le_rfl hx.ordered).span hx)]
  simp_rw [D_shift_bounce, shift_anchor, show ∀ t : I,
    l + t * (u-l) = (1 - t : ℝ) * l + t * u by intro; ring]
  exact ⟨PureOn.profile, fun h => ⟨hx,h⟩⟩

lemma PureOn.cold (hx : PureOn l u x) :
    sq (c l) x = A (u-l) * (x.length - (c l).length) :=
  (pureOn_iff_cold hx.band).mp hx

end OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Obj
