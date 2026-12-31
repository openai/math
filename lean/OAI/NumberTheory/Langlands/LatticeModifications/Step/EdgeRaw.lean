module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Upper
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Free coordinates on the divided edge group

All entries can be given arbitrarily before multiplication by the tag,
subject only to the determinant (of one side) being a unit.
This gives lifting along arbitrary local surjections, in particular
increasing the number of Witt digits.

Used also for the elementary test for a gauge to lie in the source image.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step
open Gauge (matrix)

variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S]

lemma matrix_isUnit (x : Gauge n E R) : IsUnit (matrix x) :=
  (Group.isUnit x).map _

lemma exists_gauge {a : MatFamily n E R} (h : IsUnit a) :
    ∃ x, matrix x = a :=
  ⟨Gauge.ofMatrix _ h.unit.inv h.unit.val_inv h.unit.inv_val, rfl⟩

lemma isUnit_map {f : R →+* S} (hf : IsLocalHom f) {a : MatFamily n E R} :
    IsUnit (MatFamily.map f a) ↔ IsUnit a := by
  let := hf
  simp only [Pi.isUnit_iff, MatFamily.map_apply, Matrix.isUnit_iff_isUnit_det,
    ← RingHom.map_det, isUnit_map_iff]

lemma surjective_map_mat {f : R →+* S} (hf : Function.Surjective f) :
    Function.Surjective (MatFamily.map (n := n) (E := E) f) := by
  intro a
  refine ⟨fun e => (a e).map (Function.surjInv hf), ?_⟩
  ext e i j
  exact Function.surjInv_eq hf _

lemma surjective_map_gauge {f : R →+* S} (hf : Function.Surjective f)
    (hl : IsLocalHom f) : Function.Surjective (Gauge.map (n := n) (E := E) f) := by
  intro x
  obtain ⟨a, ha⟩ := surjective_map_mat hf (matrix x)
  obtain ⟨y, rfl⟩ := exists_gauge ((isUnit_map hl).mp (ha.symm ▸ matrix_isUnit x))
  exact ⟨y, Gauge.matrix_injective ha⟩

variable (s : Step n E)

/-- Gauge-side entries obtained by multiplying the upper block by `t`. -/
def near (t : R) (a : MatFamily n E R) : MatFamily n E R := fun e =>
  Matrix.of fun i j => if s.High e i ∧ ¬ s.High e j then t * a e i j else a e i j

lemma map_near (f : R →+* S) (t) (a) :
    MatFamily.map f (s.near t a) = s.near (f t) (MatFamily.map f a) := by
  ext e i j
  simp [near, MatFamily.map_apply, RingHom.mapMatrix_apply, apply_ite f]

lemma across_near (t : R) (a) : s.Across t (s.near t a) (s.rev.near t a) := by
  rw [across_iff_entries]
  intro e i j
  by_cases h : s.High e i <;> by_cases k : s.High e j <;>
    simp [near, high_rev, h, k, mul_comm]

lemma near_both_injective {t : R} {a b} (h : s.near t a = s.near t b)
    (h' : s.rev.near t a = s.rev.near t b) : a = b := by
  ext e i j
  by_cases q : s.High e i
  · simpa [near, high_rev, q] using congrArg (fun x => x e i j) h'
  simpa [near, q] using congrArg (fun x => x e i j) h

lemma near_injective {t : R} (ht : IsRegular t) : Function.Injective (s.near t) := by
  intro a b h
  ext e i j
  have q := congrArg (fun x => x e i j) h
  simp only [near, Matrix.of_apply] at q
  split at q
  · exact ht.left q
  · exact q

private lemma det_regular {t : R} (ht : IsRegular t) (a) (e : E) :
    (s.near t a e).det = (s.rev.near t a e).det := by
  have h := congrArg Matrix.det (congrFun (s.across_near t a).1 e)
  have hr : IsRegular (s.shrink t e).det := by
    rw [shrink, Matrix.det_diagonal]
    exact IsRegular.prod (fun _ _ => by split; exact ht; exact isRegular_one)
  rw [Pi.mul_apply, Pi.mul_apply, Matrix.det_mul, Matrix.det_mul, mul_comm] at h
  exact hr.right h.symm

open Polynomial in
private lemma det_near (t : R) (a) (e : E) :
    (s.near t a e).det = (s.rev.near t a e).det := by
  -- Lift to polynomial ring to allow cancellation of the tag.
  let b := MatFamily.map C a
  let f := evalRingHom t
  have hb : MatFamily.map f b = a := by
    ext
    simp [b, f, MatFamily.map_apply, RingHom.mapMatrix_apply]
  have h := congrArg f (s.det_regular isRegular_X b e)
  rw [RingHom.map_det, RingHom.map_det, ← MatFamily.map_apply, ← MatFamily.map_apply,
    map_near, map_near, hb] at h
  simpa [f] using h

lemma isUnit_near (t : R) (a) :
    IsUnit (s.near t a) ↔ IsUnit (s.rev.near t a) := by
  simp only [Pi.isUnit_iff, Matrix.isUnit_iff_isUnit_det, det_near s]

/-- Preimage under `near` with prescribed upper entries. -/
lemma near_iff {t : R} {a b} :
    s.near t b = a ↔
      (∀ i : s.UpperIdx, t * b s.factor i.1 i.2 = a s.factor i.1 i.2) ∧
      (∀ e i j, ¬ (s.High e i ∧ ¬ s.High e j) → b e i j = a e i j) := by
  constructor
  · rintro rfl
    exact ⟨fun i => by simp [near, i.1.property, i.2.property],
      fun e i j h => by simp [near, h]⟩
  · rintro ⟨h, k⟩
    ext e i j
    rw [near, Matrix.of_apply]
    split
    · rename_i q
      obtain rfl := s.factor_of_mixed q.1 q.2
      exact h (⟨i,q.1⟩, ⟨j,q.2⟩)
    · exact k _ _ _ ‹_›

lemma exists_near {t : R} {a : MatFamily n E R}
    (h : ∀ i : s.UpperIdx, t ∣ a s.factor i.1 i.2) :
    ∃ b, s.near t b = a := by
  have h' : ∀ e i j, (s.High e i ∧ ¬ s.High e j) → ∃ v, a e i j = t * v := by
    intro e i j q
    obtain rfl := s.factor_of_mixed q.1 q.2
    exact h (⟨i,q.1⟩, ⟨j,q.2⟩)
  refine ⟨fun e => Matrix.of fun i j =>
    if q : _ then (h' e i j q).choose else a e i j, ?_⟩
  ext e i j
  rw [near, Matrix.of_apply, Matrix.of_apply]
  split_ifs with q
  · exact (h' e i j q).choose_spec.symm
  · rfl

namespace Edge

variable {s} {t : R}

/-- The coordinates of the edge group. -/
def raw (u : s.Edge t) : MatFamily n E R :=
  fun e => Matrix.of fun i j =>
    if s.High e i ∧ ¬ s.High e j then matrix (dst u) e i j
    else matrix (src u) e i j

lemma near_raw (u : s.Edge t) : s.near t u.raw = matrix (src u) := by
  ext e i j
  rw [near, raw, Matrix.of_apply, Matrix.of_apply]
  split_ifs with q
  · simpa [q.1, q.2] using ((s.across_iff_entries.mp u.across) e i j).1
  · rfl

lemma rev_near_raw (u : s.Edge t) : s.rev.near t u.raw = matrix (dst u) := by
  ext e i j
  obtain ⟨h, k⟩ := (s.across_iff_entries.mp u.across) e i j
  rw [near, raw, Matrix.of_apply, Matrix.of_apply]
  by_cases hi : s.High e i <;> by_cases hj : s.High e j <;> simp [high_rev, hi, hj] at *
  · exact k
  · exact k
  · exact h.symm

lemma raw_injective : Function.Injective (raw (s := s) (t := t)) := by
  intro a b h
  apply ext <;> apply Gauge.matrix_injective
  · rw [← near_raw, ← near_raw, h]
  · rw [← rev_near_raw, ← rev_near_raw, h]

lemma src_injective (ht : IsRegular t) : Function.Injective (src (s := s) (t := t)) := by
  intro a b h
  apply raw_injective
  apply s.near_injective ht
  rw [near_raw, near_raw, h]

lemma raw_map (f : R →+* S) {t'} (ht : f t = t') (u : s.Edge t) :
    (map f ht u).raw = MatFamily.map f u.raw := by
  subst t'
  apply s.near_both_injective (t := f t)
  · rw [near_raw, src_map, ← map_near, near_raw, Gauge.matrix_map]
  · rw [rev_near_raw, dst_map, ← map_near, rev_near_raw, Gauge.matrix_map]

lemma exists_raw {a : MatFamily n E R} (h : IsUnit (s.near t a)) :
    ∃ u : s.Edge t, u.raw = a := by
  obtain ⟨x, hx⟩ := exists_gauge h
  obtain ⟨y, hy⟩ := exists_gauge ((s.isUnit_near _ _).mp h)
  refine ⟨mk x y (by rw [hx, hy]; exact s.across_near _ _), ?_⟩
  apply s.near_both_injective (t := t)
  · rw [near_raw, src_mk, hx]
  · rw [rev_near_raw, dst_mk, hy]

lemma exists_src_iff (x : Gauge n E R) :
    (∃ u : s.Edge t, src u = x) ↔ ∀ i : s.UpperIdx, t ∣ matrix x s.factor i.1 i.2 := by
  constructor
  · rintro ⟨u, rfl⟩ i
    exact ⟨_, ((s.near_iff.mp u.near_raw).1 i).symm⟩
  · intro h
    obtain ⟨a, ha⟩ := s.exists_near h
    obtain ⟨u, rfl⟩ := exists_raw (s := s) (t := t) (a := a) (by rw [ha]; exact matrix_isUnit x)
    exact ⟨u, Gauge.matrix_injective (u.near_raw.symm.trans ha)⟩

lemma map_surjective {f : R →+* S} (hf : Function.Surjective f)
    (hl : IsLocalHom f) {t'} (ht : f t = t') :
    Function.Surjective (map (s := s) f ht) := by
  subst t'
  intro v
  obtain ⟨a, ha⟩ := surjective_map_mat hf v.raw
  have h : IsUnit (s.near t a) := by
    rw [← isUnit_map hl, map_near, ha, near_raw]
    exact matrix_isUnit _
  obtain ⟨u, rfl⟩ := exists_raw h
  exact ⟨u, raw_injective ((raw_map f rfl u).trans ha)⟩

end Edge
end OAI.NumberTheory.Langlands.LatticeModifications.Step
