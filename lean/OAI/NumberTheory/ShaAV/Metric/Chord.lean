module
public import OAI.NumberTheory.ShaAV.Metric.Size
public import OAI.NumberTheory.ShaAV.PV.Coord

/-!
# Chordal estimates

We give the basic Plücker inequalities for the sup-norm chord. In
particular it's ultrametric at nonarchimedean places. Elsewhere we use
a crude max-type triangle inequality instead of needing a metric.
-/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.RankCircuits.EC.World

variable (w : World) {ι : Type*} (x y z : ι → ℂ)

lemma wedge_comm : w.wedge x y = w.wedge y x := by
  apply w.sup_congr
  intro p
  rw [← w.v.map_neg]
  congr 1
  ring

@[simp] lemma wedge_self : w.wedge x x = 0 := by
  simp only [wedge, mul_comm, sub_self]
  exact w.sup_zero

variable [Finite ι]

@[mist_rule rhs] lemma wedge_nonneg : 0 ≤ w.wedge x y :=
  w.sup_nonneg _

lemma le_wedge (i j : ι) : w.v (x i * y j - x j * y i) ≤ w.wedge x y :=
  w.le_sup (fun p : ι × ι => x p.1 * y p.2 - x p.2 * y p.1) (i,j)

lemma wedge_eq_zero :
    w.wedge x y = 0 ↔ ∀ i j, x i * y j = x j * y i := by
  simp [wedge, funext_iff, sub_eq_zero]

@[simp, mist_rule] lemma wedge_smul_left (a : ℂ) :
    w.wedge (a • x) y = w.v a * w.wedge x y := by
  unfold wedge
  rw [← sup_smul]
  congr 1
  funext p
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

@[simp, mist_rule] lemma wedge_smul_right (a : ℂ) :
    w.wedge x (a • y) = w.v a * w.wedge x y := by
  rw [wedge_comm, wedge_smul_left, wedge_comm]

lemma wedge_le : w.wedge x y ≤ w.loss 2 * w.sup x * w.sup y := by
  refine w.sup_le (by mist only) ?_
  rintro ⟨i,j⟩
  refine (w.v_sub (x i * y j) (x j * y i)).trans ?_
  mist only [w.le_sup x i, w.le_sup y j, w.le_sup x j, w.le_sup y i]

lemma wedge_le_sub : w.wedge x y ≤ w.loss 2 * w.sup (x - y) * w.sup y := by
  have : w.wedge x y = w.wedge (x-y) y := by
    apply w.sup_congr
    intro p
    simp only [Pi.sub_apply]
    congr 1
    ring
  rw [this]
  exact w.wedge_le ..

lemma wedge_le_sub' : w.wedge x y ≤ w.loss 2 * w.sup (x - y) * w.sup x := by
  rw [wedge_comm, sup_sub_comm]
  exact w.wedge_le_sub ..

lemma sup_sub_le_wedge (i : ι) :
    w.sup (y i • x - x i • y) ≤ w.wedge x y := by
  refine w.sup_le (w.wedge_nonneg ..) fun j => ?_
  simpa [mul_comm] using w.le_wedge x y j i

lemma sub_le_wedge {x y : ι → ℂ} {i : ι} (hx : x i = 1) (hy : y i = 1) :
    w.sup (x - y) ≤ w.wedge x y := by
  simpa [hx, hy] using w.sup_sub_le_wedge x y i

lemma wedge_triangle :
    w.wedge x z * w.sup y ≤ w.loss 2 ^ 2 *
      max (w.wedge x y * w.sup z) (w.wedge y z * w.sup x) := by
  cases isEmpty_or_nonempty ι
  · simp only [sup_of_isEmpty, mul_zero, max_self, le_refl]
  obtain ⟨k, hk⟩ := w.exists_eq_sup y
  obtain ⟨⟨i,j⟩, hij⟩ := w.exists_eq_sup
    (fun p : ι × ι => x p.1 * z p.2 - x p.2 * z p.1)
  change w.v (x i * z j - x j * z i) = w.wedge x z at hij
  rw [← hk, ← hij, ← map_mul]
  have : (x i * z j - x j * z i) * y k =
    (x i * y k - x k * y i) * z j - (x j * y k - x k * y j) * z i +
      (y i * z j - y j * z i) * x k := by ring
  rw [this]
  refine (w.v_add _ _).trans ?_
  mist only [w.le_sup z i, w.le_sup z j, w.le_sup x k, w.le_wedge x y i k,
    w.le_wedge x y j k, w.le_wedge y z i j,
    w.v_sub ((x i * y k - x k * y i) * z j) ((x j * y k - x k * y j) * z i)]

end OAI.NumberTheory.RankCircuits.EC.World

namespace SAV.PV

variable (X : PV) (w : World) (x y z : X)

lemma chord_comm : X.chord w x y = X.chord w y x := by
  unfold chord
  rw [World.wedge_comm, mul_comm]

@[simp, mist_rule] lemma chord_self : X.chord w x x = 0 := by
  simp [chord]

@[mist_rule rhs] lemma chord_nonneg : 0 ≤ X.chord w x y := by
  unfold chord; mist only

@[mist_rule]
lemma wedge_coord : w.wedge (X.coord x) (X.coord y) =
    X.chord w x y * X.size w x * X.size w y := by
  unfold chord; mist only

@[simp, mist_rule] lemma chord_eq_zero {x y : X} : X.chord w x y = 0 ↔ x = y := by
  constructor
  · intro h
    have hw : w.wedge (X.coord x) (X.coord y) = 0 := by simp [X.wedge_coord, h]
    exact X.ext ((w.wedge_eq_zero ..).mp hw)
  · rintro rfl; exact X.chord_self ..

lemma chord_pos {x y : X} : 0 < X.chord w x y ↔ x ≠ y := by mist only

@[mist_rule] lemma chord_le : X.chord w x y ≤ w.loss 2 := by
  have h : w.wedge (X.coord x) (X.coord y) ≤ w.loss 2 * X.size w x * X.size w y :=
    w.wedge_le ..
  mist only [h]

@[mist_rule] lemma sup_coord : w.sup (X.coord x) = X.size w x := rfl

lemma chord_triangle :
    X.chord w x z ≤ w.loss 2 ^ 2 * max (X.chord w x y) (X.chord w y z) := by
  mist only [w.wedge_triangle (X.coord x) (X.coord y) (X.coord z)]

lemma chord_triangle_ultra [Mist.Ultra w.v] :
    X.chord w x z ≤ max (X.chord w x y) (X.chord w y z) := by
  simpa [w.loss_ultra] using X.chord_triangle w x y z

lemma minor_le_chord (i j : X.ι) :
    w.v (X.coord x i * X.coord y j - X.coord x j * X.coord y i) ≤
      X.chord w x y * X.size w x * X.size w y := by
  rw [← X.wedge_coord]; exact w.le_wedge ..

lemma wedge_rep (a b : ℂ) :
    w.wedge (a • X.coord x) (b • X.coord y) =
      X.chord w x y * w.sup (a • X.coord x) * w.sup (b • X.coord y) := by
  rw [w.wedge_smul_left, w.wedge_smul_right, X.wedge_coord,
    w.sup_smul, w.sup_smul, X.sup_coord, X.sup_coord]
  ring

lemma chord_le_sub (a b : ℂ) :
    X.chord w x y * w.sup (a • X.coord x) ≤
      w.loss 2 * w.sup (a • X.coord x - b • X.coord y) := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [zero_smul, sub_zero]; mist only
  exact le_of_mul_le_mul_right (by rw [← X.wedge_rep]; exact w.wedge_le_sub ..)
    (show 0 < w.sup (b • X.coord y) by mist +canonProp only [hb])

lemma coord_le_chord (i : X.ι) :
    w.v (X.coord x i) / X.size w x ≤
      w.loss 2 * max (X.chord w x y) (w.v (X.coord y i) / X.size w y) := by
  obtain ⟨j, hj⟩ := X.exists_peak w y
  have h := w.v_add
    (X.coord x i * X.coord y j - X.coord x j * X.coord y i)
    (X.coord x j * X.coord y i)
  rw [sub_add_cancel] at h
  mist only [h, hj.eq, X.minor_le_chord w x y i j]

lemma Peak.of_chord_lt_one {X : PV} {w : World} [Mist.Ultra w.v] {x y : X} {i : X.ι}
    (hx : X.Peak w x i) (h : X.chord w x y < 1) : X.Peak w y i := by
  unfold Peak
  mist only [hx.eq, h, X.coord_le_chord w x y i]

end SAV.PV
