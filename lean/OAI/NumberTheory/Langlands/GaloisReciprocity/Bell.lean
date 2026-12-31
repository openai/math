module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Price
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.PivotTag
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gas
import OAI.NumberTheory.Langlands.GaloisReciprocity.Screen.AdjoinPair
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gaussian
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Thermal readings on an active screen

Arithmetic for prices. We use metric `pairing` (the same as score pair).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open EN Fwd Physics

variable {S : Static} {A B D E : Alphabet} {C : Climate S}

namespace Rack

variable (R : Rack)

theorem pairing_run (p : Port A B) (x y : R.Flag A) :
    pairing (R.run p x) (R.run p y) = pairing x y := by
  rw [Score2.pairing_eq, pair_run, Score2.pairing_eq]

theorem pairing_add_ge (x y z : R.Flag A) :
    pairing x z + pairing y z ≤ pairing (x+y) z := by
  rw [← Score2.coneAdd_eq]
  exact pairing_coneAdd_ge ..

theorem pairing_add_right_ge (x y z : R.Flag A) :
    pairing x y + pairing x z ≤ pairing x (y+z) := by
  rw [pairing_comm x, pairing_comm x, pairing_comm x]
  exact R.pairing_add_ge ..

end Rack

namespace Screen

variable (X : Screen S)

theorem pairing_play (x y : S.Flag A) :
    pairing (X.play x) (X.play y) = X.rank * pairing x y := by
  rw [Score2.pairing_eq, pair_play, Score2.pairing_eq]

theorem pairing_adjoin {d e : S.Flag B} (hd : d.mean = 0) (he : e.mean = 0) (x y : X.Flag A) :
    pairing (X.adjoin x d) (X.adjoin y e) = pairing x y + X.rank * pairing d e := by
  simp [Score2.pairing_eq, pair_adjoin, hd, he]

theorem pairing_adjoin_left {d : S.Flag B} (hd : d.mean = 0) (x y : X.Flag A) :
    pairing (X.adjoin x d) (X.run (.left ..) y) = pairing x y := by
  rw [← X.adjoin_zero, X.pairing_adjoin hd (by simp)]
  simp

end Screen

namespace Climate

def bell (C : Climate S) (X : Screen S) (p : Port A B) (t : ℝ) : X.Flag B :=
  X.play (C.tag p t)

theorem bell_trans (C : Climate S) (X : Screen S) (p : Port A B) (q : Port B D) (t : ℝ) :
    C.bell X (p.trans q) t = X.run q (C.bell X p t) := by
  rw [bell, tag_trans, Screen.play_run, bell]

namespace Valid

variable (h : C.Valid) (X : Screen S)
include h

theorem bell_zero (p : Port A B) : C.bell X p 0 = 0 := by
  rw [bell, h.tag_zero, Screen.play_zero]

theorem bell_add (p : Port A B) (s t : ℝ) :
    C.bell X p (s+t) = C.bell X p s + C.bell X p t := by
  rw [bell, h.tag_add, Screen.play_add, bell, bell]

theorem bell_scale (p : Port A B) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    C.bell X p (r * t) = dilate r (C.bell X p t) := by
  rw [bell, ← h.scale_tag _ _ hr, Screen.play_scale, Score2.dilate_eq, bell]

theorem bell_hot {p : Port A D} {q : Port B D} {t : ℝ} (ht : 0 ≤ t)
    (e : ∀ x y, p.get x = p.get y ↔ q.get x = q.get y) :
    C.bell X p t = C.bell X q t := by
  rw [bell, h.tag_eq_hot ht e, bell]

theorem bell_cold {p : Port A D} {q : Port B D} {t : ℝ} (ht : t ≤ 0)
    (e : ∀ x y, p.Orbit x y ↔ q.Orbit x y) :
    C.bell X p t = C.bell X q t := by
  rw [bell, h.tag_eq_cold ht e, bell]

theorem bell_joint {p : Port A D} {q : Port B D} (a : p.Apart q) (t : ℝ) :
    C.bell X a.pair t = C.bell X p t + C.bell X q t := by
  rw [bell, h.tag_joint a, Screen.play_add, bell, bell]

theorem bell_cancel {p : Port A D} {q : Port B D} (a : p.Apart q) (t : ℝ) :
    C.bell X p t = C.bell X a.pair t + C.bell X q (-t) := by
  rw [bell, h.tag_cancel_joint a, Screen.play_add, bell, bell]

theorem pairing_bell (p : Port A D) (s t : ℝ) :
    pairing (C.bell X p s) (C.bell X p t) = X.rank * (s * t * Real.log (Nat.card A)) := by
  rw [bell, bell, Screen.pairing_play, h.pairing_tag]

theorem pairing_bell_trans (p : Port A B) (q : Port B D) (s t : ℝ) :
    pairing (C.bell X (p.trans q) s) (C.bell X q t) =
      X.rank * (s * t * Real.log (Nat.card A)) := by
  rw [bell, bell, Screen.pairing_play, h.pairing_tag_trans]

theorem pairing_bell_apart {p : Port A D} {q : Port B D} (a : p.Apart q) (s t : ℝ) :
    pairing (C.bell X p s) (C.bell X q t) = 0 := by
  rw [bell, bell, Screen.pairing_play, h.pairing_tag_apart a, mul_zero]

theorem pairing_bell_neg (p : Port A D) (t : ℝ) (y : X.Flag D) :
    pairing y (C.bell X p t) + pairing y (C.bell X p (-t)) ≤ 0 := by
  refine (X.pairing_add_right_ge ..).trans ?_
  rw [← h.bell_add, add_neg_cancel, h.bell_zero, pairing_zero]

theorem mean_gas (W : Type) (x : State C.G A) : (gas W C x).mean = 0 := by
  rw [h.gas_eq, h.mean_embed]

variable (W : Type) (y : X.Flag A) (x : State C.G B)

theorem pairing_left (p : Port D A) (t : ℝ) :
    pairing (X.adjoin y (gas W C x)) (C.bell X (p.trans (.left _ _)) t) =
      pairing y (C.bell X p t) := by
  rw [bell_trans, X.pairing_adjoin_left (h.mean_gas ..)]

theorem pairing_right (q : Port D B) (t : ℝ) :
    pairing (X.adjoin y (gas W C x)) (C.bell X (q.trans (.right _ _)) t) =
      X.rank * pairing (gas W C x) (C.tag q t) := by
  rw [bell_trans, bell, ← Screen.zero_adjoin, X.pairing_adjoin (h.mean_gas ..) (h.mean_tag ..)]
  simp

theorem pairing_right_plain (t : ℝ) :
    pairing (X.adjoin y (gas W C x)) (C.bell X (.right _ _) t) =
      X.rank * (t * (temp W * lon x)) := by
  simpa only [Port.refl_trans, tag_refl, h.pairing_gas_thermal] using
    h.pairing_right X W y x (.refl _) t

theorem bill (b : Ori) (p : Port B (A.prod B))
    (hp : C.tag p (-pole W b) = C.tag (.right _ _) (-pole W b)) :
    0 ≤ -(X.adjoin y (gas W C x)).pair (X.play (C.tag p (pole W b))) +
      X.rank * plain W C b x := by
  have h₁ := h.pairing_bell_neg X p (pole W b) (X.adjoin y (gas W C x))
  have he : C.bell X p (-pole W b) = C.bell X (.right _ _) (-pole W b) :=
    congrArg _ hp
  rw [he, h.pairing_right_plain, bell, Score2.pairing_eq] at h₁
  rw [h.plain_eq]
  linarith

variable {W} [Finite W] [CommRing W]
variable {υ ι : Type} [Fintype υ] [Fintype ι] (p : Port (GroupLab W υ) A) (b : Ori)

theorem price_nonneg (x : State C.G (WordLab W)) (r : υ → W) :
    0 ≤ price C p b X y x r :=
  h.bill X W y x b _ (h.opposite_pivot ..)

theorem price_zero (x : State C.G (WordLab W)) :
    price C p b X y x 0 = 0 := by
  rw [price, pivot_zero, ← Score2.pairing_eq, ← bell, h.pairing_right_plain,
    h.plain_eq, neg_add_cancel]

theorem stackPrice_nonneg (x : State C.G (GroupLab W ι)) (r : ι → υ → W) :
    0 ≤ stackPrice C p b X y x r :=
  h.bill X W y x b _ (h.opposite_stack ..)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid
