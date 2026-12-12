module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Geometry.Ball.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Transcendence.Curves.Taylor.RationalGrowth

/-!
# Evaluation of equations on polydiscs

Evaluating at points commutes with affine restriction and scalar extension.
The radius exhaustion is cofinal over any extension of an algebraically
closed nontrivially normed field.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Geometry

open TateAlgebra

variable {ι : Type} {K : Type*} [NontriviallyNormedField K]
  (L : Type*) [NontriviallyNormedField L] [NormedAlgebra K L]

namespace OpenBox

variable (K) in
/-- Exhaustion scales truly reach up to the specified radii, assuming L extends
an algebraically closed K. -/
theorem cofinal [IsAlgClosed K]
    (b : OpenBox ι L) (r : ι → ℝ) (hr : ∀ i, r i ≤ 1 ∧ r i < b.radius i) :
    ∃ s : Point ι L, ∀ i,
      s.val i ≠ 0 ∧ r i ≤ ‖s.val i‖ ∧ ‖s.val i‖ < b.radius i := by
  have (i : ι) : ∃ a : L, ‖a‖ ≤ 1 ∧ a ≠ 0 ∧ r i ≤ ‖a‖ ∧ ‖a‖ < b.radius i := by
    rcases lt_or_ge 1 (b.radius i) with h | h
    · exact ⟨1, norm_one.le, one_ne_zero, (hr i).1.trans_eq norm_one.symm, norm_one.trans_lt h⟩
    obtain ⟨a, ha, ha'⟩ := Curves.DiskEstimates.lt_norm_lt K (le_max_left ..)
      (max_lt (b.radius_pos i) (hr i).2)
    exact ⟨algebraMap K L a, (norm_algebraMap' _ _).trans_le (ha'.le.trans h),
      norm_pos_iff.mp (((max_lt_iff.mp ha).1).trans_eq (norm_algebraMap' _ _).symm),
      (max_lt_iff.mp ha).2.le.trans_eq (norm_algebraMap' _ _).symm, (norm_algebraMap' _ _).trans_lt ha'⟩
  choose a ha h using this
  exact ⟨⟨a, ha⟩, h⟩

@[simp]
lemma mem_extend_carrier (b : OpenBox ι K) (x : Point ι K) :
    x.extend L ∈ (b.extend L).carrier ↔ x ∈ b.carrier := by
  change (∀ i, ‖algebraMap K L (x.val i) - algebraMap K L (b.center.val i)‖ < b.radius i) ↔ _
  simp_rw [← map_sub, norm_algebraMap']
  rfl

lemma isOpen_carrier [Finite ι] (b : OpenBox ι K) : IsOpen b.carrier := by
  unfold carrier
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt
    (((continuous_apply i).comp continuous_subtype_val).sub continuous_const).norm continuous_const

end OpenBox

def Point.zero (ι : Type) (K : Type*) [NontriviallyNormedField K] : Point ι K :=
  ⟨fun _ ↦ 0, by simp⟩

variable [IsUltrametricDist K]

def Point.shift (c s x : Point ι K) : Point ι K :=
  ⟨fun i => c.val i + s.val i * x.val i, fun i =>
    (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (c.property i) ((norm_mul_le ..).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (s.property i)).trans (x.property i))))⟩

@[simp]
lemma Point.shift_zero (c s : Point ι K) : Point.shift c s (Point.zero ι K) = c := by
  ext; simp [Point.shift, Point.zero]

lemma Point.shift_le (c s x : Point ι K) (i) :
    ‖(Point.shift c s x).val i - c.val i‖ ≤ ‖s.val i‖ := by
  simpa only [Point.shift, add_sub_cancel_left, norm_mul, mul_one] using
    mul_le_mul_of_nonneg_left (x.property i) (norm_nonneg (s.val i))

lemma Point.shift_range (c s x : Point ι K) (hs : ∀ i, s.val i ≠ 0)
    (hx : ∀ i, ‖x.val i - c.val i‖ ≤ ‖s.val i‖) :
    ∃ y, Point.shift c s y = x := by
  let y : Point ι K := ⟨fun i => (x.val i - c.val i) / s.val i, fun i =>
    (norm_div ..).trans_le ((div_le_one (norm_pos_iff.mpr (hs i))).mpr (hx i))⟩
  refine ⟨y, ?_⟩
  ext i
  simp [y, Point.shift, mul_div_cancel₀ _ (hs i)]


@[simp]
lemma Ball.map_extend_self (I : Ideal (Ball ι K)) :
    I.map (Ball.extend K) = I := by
  rw [show Ball.extend K = RingHom.id (Ball ι K) from
    RingHom.ext fun f => Ball.extend_self f, Ideal.map_id]

/-- Specialization back to the original field is literal. -/
theorem Ball.over_self :
    (∀ x : Point ι K, x.extend K = x) ∧ (∀ b : OpenBox ι K, b.extend K = b) ∧
    (∀ I : Ideal (Ball ι K), I.map (Ball.extend K) = I) :=
  ⟨fun _ => rfl, fun _ => rfl, Ball.map_extend_self⟩

variable [CompleteSpace K]

namespace Point

lemma mem_zeros_iff (x : Point ι K) (I : Ideal (Ball ι K)) :
    x ∈ Zeros I ↔ ∀ f ∈ I, x.eval f = 0 := by
  change I ≤ RingHom.ker x.eval ↔ _
  simp [SetLike.le_def, RingHom.mem_ker]

@[simp]
lemma eval_restrict (c s x : Point ι K) (f : Ball ι K) :
    x.eval (Ball.restrict c s f) = (Point.shift c s x).eval f := by
  refine T.map_unique (x.eval.comp (Ball.restrict c s)) (Point.shift c s x).eval
    (x.continuous_eval.comp (Ball.continuous_restrict _ _))
    (Point.continuous_eval _) (fun i ↦ ?_) f
  simp [Ball.restrict_X, Ball.affine, Point.shift]

lemma mem_zeros_map_iff {R : Type*} [CommRing R] (g : R →+* Ball ι K) (I : Ideal R)
    (x : Point ι K) :
    x ∈ Zeros (I.map g) ↔ ∀ f ∈ I, x.eval (g f) = 0 := by
  change I.map g ≤ RingHom.ker x.eval ↔ _
  rw [Ideal.map_le_iff_le_comap]
  simp [SetLike.le_def, RingHom.mem_ker]

@[simp]
lemma mem_zeros_restrict (c s x : Point ι K) (I : Ideal (Ball ι K)) :
    x ∈ Zeros (I.map (Ball.restrict c s)) ↔ Point.shift c s x ∈ Zeros I :=
  (mem_zeros_map_iff (Ball.restrict c s).toRingHom ..).trans
    (by simp [mem_zeros_iff])

end Point

variable [IsUltrametricDist L] [CompleteSpace L]

@[simp]
lemma Point.eval_extend (x : Point ι K) (f : Ball ι K) :
    (x.extend L).eval (Ball.extend L f) = algebraMap K L (x.eval f) := by
  apply (Ball.hasSum_eval _ _).unique
  simpa only [Ball.coeff_extend, Point.extend, Function.comp_def, map_mul, map_mon] using
    (Ball.hasSum_eval x f).map _ (continuous_algebraMap K L)

@[simp]
lemma Point.extend_mem_zeros (x : Point ι K) (I : Ideal (Ball ι K)) :
    x.extend L ∈ Zeros (I.map (Ball.extend L)) ↔ x ∈ Zeros I := by
  rw [Point.mem_zeros_map_iff, Point.mem_zeros_iff]
  simp [map_eq_zero_iff _ (algebraMap K L).injective]

namespace Ball

lemma extend_restrict (c s : Point ι K) (f : Ball ι K) :
    extend L (restrict c s f) = restrict (c.extend L) (s.extend L) (extend L f) := by
  symm
  apply (hasSum_restrict _ _ _).unique
  have e i : extend L (affine c s i) = affine (c.extend L) (s.extend L) i := by
    simp [affine, Point.extend]
  simpa only [Function.comp_def, Algebra.smul_def, map_mul, extend_algebraMap, map_mon, e,
    coeff_extend] using (hasSum_restrict c s f).map _ (continuous_extend L)

lemma extend_restrict_map (c s : Point ι K) (I : Ideal (Ball ι K)) :
    (I.map (restrict c s)).map (extend L) =
      (I.map (extend L)).map (restrict (c.extend L) (s.extend L)) := by
  change (I.map (restrict c s).toRingHom).map (extend L) =
      (I.map (extend L)).map (restrict (c.extend L) (s.extend L)).toRingHom
  rw [Ideal.map_map, Ideal.map_map]
  exact congrArg (fun g => I.map g) (RingHom.ext fun _ => extend_restrict ..)

end Ball

end OAI.NumberTheory.Transcendence.PadicSchanuel.Geometry
