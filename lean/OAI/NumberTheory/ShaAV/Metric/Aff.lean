module
public import OAI.NumberTheory.ShaAV.Metric.Chord
public import OAI.NumberTheory.ShaAV.PV.Forms

/-!
# Comparing chordal and affine distances

At a nonarchimedean world, on an affine patch where the chosen coordinate
is maximal, chordal distance equals the sup norm distance. Elsewhere we
give comparisons costing factors in the coordinate ratios.
-/

public section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace SAV.PV

variable (X : PV) (w : World)

lemma aff_eq_inv_smul (x : X) (i : X.ι) :
    X.aff x i = (X.coord x i)⁻¹ • X.coord x :=
  funext fun _ => div_eq_inv_mul ..

@[mist_rule] lemma v_aff (x : X) (i j : X.ι) :
    w.v (X.aff x i j) = w.v (X.coord x j) / w.v (X.coord x i) :=
  map_div₀ ..

@[mist_rule] lemma sup_aff (x : X) (i : X.ι) :
    w.sup (X.aff x i) = X.size w x / w.v (X.coord x i) := by
  rw [aff_eq_inv_smul, w.sup_smul, map_inv₀, X.sup_coord, div_eq_inv_mul]

lemma peak_iff_sup_aff (x : X) (i : X.ι) :
    X.Peak w x i ↔ w.sup (X.aff x i) = 1 := by
  unfold Peak; mist only

lemma wedge_aff (x y : X) (i j : X.ι) :
    w.wedge (X.aff x i) (X.aff y j) =
      X.chord w x y * w.sup (X.aff x i) * w.sup (X.aff y j) := by
  rw [aff_eq_inv_smul, aff_eq_inv_smul, wedge_rep]

variable {x y : X} {i : X.ι}

lemma one_le_sup_aff (hx : X.coord x i ≠ 0) : 1 ≤ w.sup (X.aff x i) := by
  mist +canonProp only [hx]

lemma aff_sub_le (hx : X.coord x i ≠ 0) (hy : X.coord y i ≠ 0) :
    w.sup (X.aff x i - X.aff y i) ≤
      X.chord w x y * w.sup (X.aff x i) * w.sup (X.aff y i) := by
  rw [← wedge_aff]
  exact w.sub_le_wedge (i := i) (div_self hx) (div_self hy)

lemma aff_sub_le_of_bounds {B : ℝ} (hx : X.coord x i ≠ 0) (hy : X.coord y i ≠ 0)
    (hxB : w.sup (X.aff x i) ≤ B) (hyB : w.sup (X.aff y i) ≤ B) :
    w.sup (X.aff x i - X.aff y i) ≤ B ^ 2 * X.chord w x y := by
  mist only [X.aff_sub_le w hx hy, hxB, hyB]

lemma chord_le_aff' (x y : X) (i j : X.ι) :
    X.chord w x y * w.sup (X.aff x i) ≤ w.loss 2 * w.sup (X.aff x i - X.aff y j) := by
  rw [aff_eq_inv_smul, aff_eq_inv_smul]
  exact X.chord_le_sub ..

lemma chord_le_aff (hx : X.coord x i ≠ 0) (y : X) :
    X.chord w x y ≤ w.loss 2 * w.sup (X.aff x i - X.aff y i) := by
  mist only [X.chord_le_aff' w x y i i, X.one_le_sup_aff w hx]

lemma aff_bound_of_chord {B : ℝ} (hx : X.coord x i ≠ 0) (hxB : w.sup (X.aff x i) ≤ B)
    (h : X.chord w x y < (w.loss 2 * B)⁻¹) :
    X.coord y i ≠ 0 ∧ w.sup (X.aff y i) ≤ w.loss 2 * B := by
  mist +canonProp only [X.coord_le_chord w x y i, hx, hxB, h]

lemma sup_aff_eq_of_chord [Mist.Ultra w.v]
    (h : X.chord w x y < (w.sup (X.aff x i))⁻¹) :
    w.sup (X.aff y i) = w.sup (X.aff x i) := by
  have h' := X.coord_le_chord w y x i
  rw [X.chord_comm] at h'
  mist +canonProp only [X.coord_le_chord w x y i, h', h]

variable {X w}

lemma Peak.sup_aff (hx : X.Peak w x i) : w.sup (X.aff x i) = 1 :=
  (X.peak_iff_sup_aff ..).mp hx

lemma Peak.aff_le (hx : X.Peak w x i) (j : X.ι) : w.v (X.aff x i j) ≤ 1 := by
  mist only [hx.eq]

lemma Peak.aff_sub_le (hx : X.Peak w x i) (hy : X.Peak w y i) :
    w.sup (X.aff x i - X.aff y i) ≤ X.chord w x y := by
  simpa [hx.sup_aff, hy.sup_aff] using X.aff_sub_le w hx.ne hy.ne

lemma Peak.aff_sub_eq [Mist.Ultra w.v] (hx : X.Peak w x i) (hy : X.Peak w y i) :
    w.sup (X.aff x i - X.aff y i) = X.chord w x y := by
  mist only [hx.aff_sub_le hy, X.chord_le_aff w hx.ne y]

lemma Peak.aff_bound_of_chord (hx : X.Peak w x i)
    (h : X.chord w x y < (w.loss 2)⁻¹) :
    X.coord y i ≠ 0 ∧ w.sup (X.aff y i) ≤ w.loss 2 := by
  simpa using X.aff_bound_of_chord w hx.ne hx.sup_aff.le (y := y) (by simpa)

lemma Peak.aff_sub_le_of_chord (hx : X.Peak w x i)
    (h : X.chord w x y < (w.loss 2)⁻¹) :
    w.sup (X.aff x i - X.aff y i) ≤ w.loss 2 * X.chord w x y := by
  obtain ⟨hy, hy'⟩ := hx.aff_bound_of_chord h
  mist only [X.aff_sub_le w hx.ne hy, hx.sup_aff, hy']

end SAV.PV
