module
public import OAI.NumberTheory.ShaAV.Metric.Chord
public import OAI.NumberTheory.ShaAV.Metric.API

/-!
# Group operations and chordal distance

We record elementary consequences of `MetricKit`: Lipschitz translations,
which are actually isometries in the good case, where we also have separation
of prime-to-residue-characteristic torsion.

We also introduce `gap`, the supremum of the translated chordal distances:
invariant everywhere and bounded by a constant times the chordal distance.
This can simplify long chains of estimates in the ultrametric case. In
particular, *all* integer multiplications are uniformly Lipschitz there.
-/

public section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace SAV.AV

variable (X : AV) (w : World)

section

variable (x y z : X)

/-- Invariant version of the chordal distance. -/
@[expose] def gap : ℝ :=
  ⨆ z, X.chord w (x + z) (y + z)

lemma gap_le {x y : X} {r : ℝ} (h : ∀ z, X.chord w (x + z) (y + z) ≤ r) :
    X.gap w x y ≤ r :=
  ciSup_le h

lemma le_gap : X.chord w (x + z) (y + z) ≤ X.gap w x y :=
  le_ciSup (f := fun z => X.chord w (x + z) (y + z)) (by
    use w.loss 2
    rintro _ ⟨z, rfl⟩
    exact X.chord_le ..) z

@[mist_rule rhs] lemma chord_le_gap : X.chord w x y ≤ X.gap w x y := by
  simpa using X.le_gap w x y 0

lemma gap_nonneg : 0 ≤ X.gap w x y := by mist only

lemma gap_comm : X.gap w x y = X.gap w y x :=
  iSup_congr fun _ => X.chord_comm ..

@[simp] lemma gap_self : X.gap w x x = 0 := by simp [gap]

@[simp, mist_rule] lemma gap_eq_zero : X.gap w x y = 0 ↔ x = y := by
  refine ⟨fun h => ?_, by rintro rfl; exact X.gap_self ..⟩
  mist only [h]

lemma gap_le_loss : X.gap w x y ≤ w.loss 2 :=
  X.gap_le w fun _ => X.chord_le ..

@[simp] lemma gap_add_right : X.gap w (x + z) (y + z) = X.gap w x y := by
  apply le_antisymm
  · refine X.gap_le w fun u => ?_
    rw [add_assoc, add_assoc]
    exact X.le_gap ..
  · refine X.gap_le w fun u => ?_
    simpa [add_assoc] using X.le_gap w (x+z) (y+z) (-z+u)

@[simp] lemma gap_add_left : X.gap w (x + y) (x + z) = X.gap w y z := by
  rw [add_comm x, add_comm x, gap_add_right]

@[simp] lemma gap_sub_zero : X.gap w (x - y) 0 = X.gap w x y := by
  rw [← X.gap_add_right w _ _ y, sub_add_cancel, zero_add]

lemma gap_eq {x y z t : X} (h : x - y = z - t) : X.gap w x y = X.gap w z t := by
  rw [← gap_sub_zero, h, gap_sub_zero]

@[simp] lemma gap_neg : X.gap w (-x) (-y) = X.gap w x y := by
  rw [gap_comm]
  exact X.gap_eq w (by abel)

@[simp] lemma gap_neg_zero : X.gap w (-x) 0 = X.gap w x 0 := by
  simpa using X.gap_neg w x 0

end

section

variable [Mist.Ultra w.v] (x y z t : X)

lemma gap_triangle :
    X.gap w x z ≤ max (X.gap w x y) (X.gap w y z) :=
  X.gap_le w fun u => (X.chord_triangle_ultra w _ (y+u) _).trans
    (max_le_max (X.le_gap ..) (X.le_gap ..))

lemma gap_add :
    X.gap w (x + y) (z + t) ≤ max (X.gap w x z) (X.gap w y t) := by
  simpa using X.gap_triangle w (x+y) (z+y) (z+t)

lemma gap_sub :
    X.gap w (x - y) (z - t) ≤ max (X.gap w x z) (X.gap w y t) := by
  simpa only [sub_eq_add_neg, gap_neg] using X.gap_add w x (-y) z (-t)

lemma gap_nsmul (n : ℕ) (x y : X) :
    X.gap w (n • x) (n • y) ≤ X.gap w x y := by
  induction n with
  | zero => simpa using X.gap_nonneg w x y
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact (X.gap_add ..).trans (max_le ih le_rfl)

lemma gap_zsmul (n : ℤ) (x y : X) :
    X.gap w (n • x) (n • y) ≤ X.gap w x y := by
  cases n with
  | ofNat m => simpa using X.gap_nsmul w m x y
  | negSucc m =>
    rw [negSucc_zsmul, negSucc_zsmul, gap_neg]
    exact X.gap_nsmul ..

end

variable [MetricKit] [X.Standard] [X.Algebraic]

section

variable (x y z t : X)

lemma chord_add_right_le :
    X.chord w (x + z) (y + z) ≤ X.slack w * X.chord w x y := by
  simpa [max_eq_left (X.chord_nonneg w x y)] using X.chord_add_le w x z y z

lemma chord_add_left_le :
    X.chord w (x + y) (x + z) ≤ X.slack w * X.chord w y z := by
  rw [add_comm x, add_comm x]
  exact X.chord_add_right_le ..

@[mist_rule] lemma gap_le_chord : X.gap w x y ≤ X.slack w * X.chord w x y :=
  X.gap_le w (X.chord_add_right_le w x y)

lemma chord_of_sub_eq {x y z t : X} (h : x - y = z - t) :
    X.chord w x y ≤ X.slack w * X.chord w z t :=
  (X.chord_le_gap ..).trans ((X.gap_eq w h).le.trans (X.gap_le_chord ..))

lemma chord_neg_le :
    X.chord w (-x) (-y) ≤ X.slack w * X.chord w x y := by
  rw [X.chord_comm]; exact X.chord_of_sub_eq w (by abel)

lemma chord_sub_zero_le :
    X.chord w (x - y) 0 ≤ X.slack w * X.chord w x y :=
  X.chord_of_sub_eq w (sub_zero _)

lemma chord_le_sub_zero :
    X.chord w x y ≤ X.slack w * X.chord w (x - y) 0 :=
  X.chord_of_sub_eq w (sub_zero _).symm

lemma chord_sub_le :
    X.chord w (x - y) (z - t) ≤ X.slack w ^ 2 *
      max (X.chord w x z) (X.chord w y t) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine (X.chord_add_le ..).trans ?_
  mist only [X.chord_neg_le w y t]

end

lemma chord_nsmul_le [Mist.Ultra w.v] (n : ℕ) (x y : X) :
    X.chord w (n • x) (n • y) ≤ X.slack w * X.chord w x y :=
  (X.chord_le_gap ..).trans ((X.gap_nsmul w n x y).trans (X.gap_le_chord ..))

lemma chord_zsmul_le [Mist.Ultra w.v] (n : ℤ) (x y : X) :
    X.chord w (n • x) (n • y) ≤ X.slack w * X.chord w x y :=
  (X.chord_le_gap ..).trans ((X.gap_zsmul w n x y).trans (X.gap_le_chord ..))

section Good

variable {w} (hs : X.slack w = 1)
include hs

lemma gap_eq_chord (x y : X) : X.gap w x y = X.chord w x y := by
  mist only [hs]

lemma chord_add_right (x y z : X) : X.chord w (x + z) (y + z) = X.chord w x y := by
  simp [← X.gap_eq_chord hs]

lemma chord_add_left (x y z : X) : X.chord w (x + y) (x + z) = X.chord w y z := by
  simp [← X.gap_eq_chord hs]

lemma chord_sub_zero (x y : X) : X.chord w (x - y) 0 = X.chord w x y := by
  simp [← X.gap_eq_chord hs]

lemma chord_neg (x y : X) : X.chord w (-x) (-y) = X.chord w x y := by
  simp [← X.gap_eq_chord hs]

variable [Mist.Ultra w.v] {n : ℕ} (hn : w.v n = 1) {x y : X}
include hn

lemma chord_nsmul_zero (hx : X.chord w x 0 < 1) :
    X.chord w (n • x) 0 = X.chord w x 0 :=
  (X.metricLaws w).nsmul hs n hn x hx

lemma chord_nsmul (hx : X.chord w x y < 1) :
    X.chord w (n • x) (n • y) = X.chord w x y := by
  rw [← X.chord_sub_zero hs, ← smul_sub,
      X.chord_nsmul_zero hs hn (by rwa [X.chord_sub_zero hs]),
      X.chord_sub_zero hs]

lemma eq_of_nsmul_eq (h : n • x = n • y) (hx : X.chord w x y < 1) : x = y :=
  (X.chord_eq_zero w).mp (by rw [← X.chord_nsmul hs hn hx, h, X.chord_self])

/-- Prime-to-residue-characteristic torsion is separated. -/
lemma torsion_sep (hne : x ≠ y) (h : n • x = n • y) : X.chord w x y = 1 :=
  le_antisymm (by mist only) (not_lt.mp fun hx => hne (X.eq_of_nsmul_eq hs hn h hx))

lemma exists_nsmul_eq_of_chord (h : X.chord w x (n • y) < 1) :
    ∃ z, n • z = x ∧ X.chord w z y = X.chord w x (n • y) := by
  rw [← X.chord_sub_zero hs] at h
  obtain ⟨u, hu, he⟩ := (X.metricLaws w).surj hs n hn _ h
  refine ⟨u+y, by rw [smul_add, he, sub_add_cancel], ?_⟩
  rw [← X.chord_sub_zero hs, add_sub_cancel_right,
      ← X.chord_nsmul_zero hs hn hu, he, X.chord_sub_zero hs]

lemma exists_nsmul_eq_near_zero (h : X.chord w x 0 < 1) :
    ∃ y, n • y = x ∧ X.chord w y 0 = X.chord w x 0 := by
  simpa using X.exists_nsmul_eq_of_chord hs hn (x := x) (y := 0) (by simpa)

lemma exists_torsion_near (h : X.chord w (n • x) 0 < 1) :
    ∃ t, n • t = 0 ∧ X.chord w x t = X.chord w (n • x) 0 := by
  rw [X.chord_comm] at h
  obtain ⟨t, ht, hxt⟩ := X.exists_nsmul_eq_of_chord hs hn h
  exact ⟨t, ht, by rw [X.chord_comm, hxt, X.chord_comm]⟩

end Good
end SAV.AV
