module

public import OAI.NumberTheory.Langlands.LMS.Disintegration.AggregateDefs
public import OAI.NumberTheory.Langlands.LMS.Average
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Geometry of a disintegration

Segments and dilations disintegrate, by the comparison inequality and polarization.
-/

public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory _root_.Filter

namespace Disintegration

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} [MeasurableSpace Ω]
  {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  (d : Disintegration S μ L) {A : Row C} {x y : S A} {f g : (i : Ω) → L i A}

lemma avg_dist_sq (x y : S A) :
    Average μ (dist x y ^ 2) (fun i => dist (d.rep x i) (d.rep y i) ^ 2) :=
  ⟨d.integrable_dist_sq x y, d.integral_dist_sq x y⟩

variable {d} in
lemma Rel.avg_dist_sq (hx : d.Rel x f) (hy : d.Rel y g) :
    Average μ (dist x y ^ 2) (fun i => dist (f i) (g i) ^ 2) :=
  ⟨hx.integrable_dist_sq hy, hx.integral_dist_sq hy⟩

variable {d} in
lemma Rel.avg_dist_zero_sq (hx : d.Rel x f) :
    Average μ (dist x 0 ^ 2) (fun i => dist (f i) 0 ^ 2) :=
  hx.avg_dist_sq (d.rel_zero A)

lemma avg_dist_zero_sq (x : S A) :
    Average μ (dist x 0 ^ 2) (fun i => dist (d.rep x i) 0 ^ 2) :=
  (d.rel_rep x).avg_dist_zero_sq

variable {d} in
lemma Rel.avg_pairing (hx : d.Rel x f) (hy : d.Rel y g) :
    Average μ (pairing x y) (fun i => pairing (f i) (g i)) :=
  ((hx.avg_dist_zero_sq.add hy.avg_dist_zero_sq).sub (hx.avg_dist_sq hy)).div_const _

lemma avg_pairing (x y : S A) :
    Average μ (pairing x y) (fun i => pairing (d.rep x i) (d.rep y i)) :=
  (d.rel_rep x).avg_pairing (d.rel_rep y)

variable {d} in
lemma Rel.interp (hx : d.Rel x f) (hy : d.Rel y g) (t : ℝ) :
    d.Rel (interp x y t) (fun i => interp (f i) (g i) t) := by
  wlog ht : 0 ≤ t ∧ t ≤ 1 generalizing t
  · simpa only [interp_clamp] using
      this (max 0 (min t 1)) ⟨le_max_left .., max_le zero_le_one (min_le_right ..)⟩
  have hz := d.rel_rep (Langlands.interp x y t)
  have e := (((hx.avg_dist_sq hz).const_mul (1 - t)).add
      ((hy.avg_dist_sq hz).const_mul t)).sub
    ((hx.avg_dist_sq hy).const_mul (t * (1 - t)))
  have hn i := dist_interp_sq_le (f i) (g i) (d.rep (Langlands.interp x y t) i) ht.1 ht.2
  refine (e.zero_iff (.of_forall (fun i => (sq_nonneg _).trans (hn i))) |>.mp ?_).mono ?_
  · rw [dist_comm x (Langlands.interp ..), dist_comm y (Langlands.interp ..),
      dist_interp_left x y ht.1 ht.2, dist_interp_right x y ht.1 ht.2]
    ring
  · intro i hi
    exact (dist_eq_zero.mp (sq_eq_zero_iff.mp <|
      le_antisymm ((hn i).trans_eq hi) (sq_nonneg _))).symm

lemma rep_interp (x y : S A) (t : ℝ) :
    ∀ᵐ i ∂μ, d.rep (interp x y t) i = interp (d.rep x i) (d.rep y i) t :=
  (d.rel_rep x).interp (d.rel_rep y) t

variable [S.Cone] [∀ i, (L i).Cone]

variable {d} in
lemma Rel.dilate (hx : d.Rel x f) (r : ℝ) :
    d.Rel (dilate r x) (fun i => dilate r (f i)) := by
  wlog hr : 0 ≤ r generalizing r
  · simpa only [dilate_clamp] using this (max r 0) (le_max_right ..)
  let z := Langlands.dilate r x
  have hz := d.rel_rep z
  have e : Average μ (dist z (Langlands.dilate r x) ^ 2)
      (fun i => dist (d.rep z i) (Langlands.dilate r (f i)) ^ 2) := by
    rw [dist_sq_eq]
    simp_rw [dist_sq_eq (d.rep z _) (Langlands.dilate ..), dist_dilate_zero _ hr,
      pairing_dilate_right _ _ hr, mul_pow]
    exact (hz.avg_dist_zero_sq.add (hx.avg_dist_zero_sq.const_mul _)).sub
      (((hz.avg_pairing hx).const_mul _).const_mul _)
  have he := (e.zero_iff (.of_forall fun _ => sq_nonneg _)).mp (by simp [z])
  exact he.mono (fun _ h => dist_eq_zero.mp (sq_eq_zero_iff.mp h))

lemma rep_dilate (x : S A) (r : ℝ) :
    ∀ᵐ i ∂μ, d.rep (dilate r x) i = dilate r (d.rep x i) :=
  (d.rel_rep x).dilate r

end Disintegration
end OAI.NumberTheory.Langlands.LMS
