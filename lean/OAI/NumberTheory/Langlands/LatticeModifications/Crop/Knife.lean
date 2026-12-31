module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Blur
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Assay
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Gaussian
public import OAI.NumberTheory.Langlands.Mills

/-!
# Two-ended cut

One token, one position, on a padded wire. Coupons are the fully
saturated cuts; `Ladder` records their relation to the ideal beam
point. Besides the pair/norm measurements we ask only a row
comparison (`Panel`), meaning that state interpolations and Gaussian
gaps can be computed on this wire. No pole or analytic structure
needed any more.

The Knife theorem compares billed crop against coupons with all
probes. It allows a little perturbation ("jiggle") on the first
input, which enables us to infer stability under moves without
repeating the computation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open Combinatorics.Langlands

open Real

def weight (m : Micro) (s : ℝ) := m.tail * exp (-s)

lemma weight_pos (m : Micro) (s : ℝ) : 0 < weight m s := by unfold weight; positivity

positivity_by Crop.weight _ _ using weight_pos

def strike (m : Micro) (s : ℝ) := m.peak^2 + s

def jig (m : Micro) (H : ℝ) := m.M ^ (-0.1:ℝ) * H

def due (m : Micro) (s H : ℝ) :=
  (late m H - early m H) * price m.peak (strike m s)

lemma due_linear (m : Micro) (s H : ℝ) : due m s H = due m s 1 * H := by
  unfold due late early
  ring

structure Regime (m : Micro) (s H R : ℝ) : Prop where
  massive : Massive m
  score : |s| ≤ m.lg
  height : 0 < H
  width : H ≤ R
  bound : R ≤ m.M ^ (0.01:ℝ) * H

variable {Y : Type} [Lattice Y] [Ranked Y] [BT Y]

structure Coupon (W p : ℝ) (o E : Y) : Prop where
  top : E ≤ o
  base : shift o (-W) ≤ E
  rate {t} : t ∈ Set.Icc 0 W → gap E (shift o (-t)) = t * p

/-- Pay y against cap o at window width W. -/
def pay (o : Y) (W : ℝ) (y : Y) := y ⊓ o ⊔ shift o (-W)

structure Ladder (m : Micro) (H W : ℝ) (o z : Y) (E : ℝ → Y) : Prop where
  anti : Antitone E
  coupon (s) : Coupon W (m.leafTail s) o (E s)
  lower (s) : E s ≤ pay o W (shift z (-(strike m s * late m H)))
  upper (s) : pay o W (shift z (-(strike m s * late m H + W))) ≤ E s

/-- Report after subtracting the exact moment b. -/
def report (m : Micro) (s b l : ℝ) (y : Y) :=
  shift y (-(strike m s * l + b))

def probe (u v : Y) (a : ℝ) (g : Y) := gap (shift u a) (v ⊓ g)

/-- Comparison of all probes. -/
def Spike (m : Micro) (s H R : ℝ) (o E u v : Y) : Prop :=
  ∀ a g, |a| ≤ jig m H → shift o (-(2*R)) ≤ g →
    |probe u v a g - due m s H - gap E g| ≤ 100 * jig m H * weight m s

/-- Pole blur to reserve precision. -/
abbrev Near (m : Micro) (H : ℝ) (x y : Y) :=
  Blur (reserve m) (4 * microstep m * H) x y

lemma Coupon.lip {W p : ℝ} {o E : Y} (k : Coupon W p o E) {g : Y}
    (hg : shift o (-W) ≤ g) {t : ℝ} (ht : t ∈ Set.Icc 0 W) :
    gap E g - gap E (shift g t) ≤ t * p := by
  refine (gap_raise hg ht.1).trans ?_
  rw [shift_shift, show -W+t = -(W-t) by ring, k.rate ⟨ht.1.trans ht.2, le_rfl⟩,
      k.rate ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩]
  exact le_of_eq (by ring)

lemma probe_blur {p d : ℝ} {u v u' v' : Y} (hu : Blur p d u u') (hv : Blur p d v v')
    {g g'} (hg : shift g' (-d) ≤ g) (a : ℝ) :
    probe u v a g ≤ probe u' v' (a+2*d) g' + 2*p*d := by
  unfold probe
  have hi : gap (shift (v' ⊓ g') (-d)) (v ⊓ g) ≤ p*d := by
    rw [shift_inf]
    refine (gap_inf₂ ..).trans ?_
    rw [gap_eq_zero.mpr hg, add_zero, gap_shift_left, neg_neg]
    exact hv.left
  refine (gap_triangle _ (shift (shift u' a) d) _).trans ?_
  refine (add_le_add (hu.move a).right ((gap_triangle _ _ _).trans
    (add_le_add le_rfl hi))).trans ?_
  rw [gap_shift_right, neg_neg, shift_shift, shift_shift]
  rw [show d+d = 2*d by ring]; linarith

variable {X : Type} [MetricSpace X] [MetricSpace Y]

structure Panel (f : X → Y) : Prop where
  cost (x y b) : gap (f x) (shift (f y) b) = price (dist x y) b
  geo (x y) {t} : t ∈ Set.Icc 0 1 → f (interp x y t) = interp (f x) (f y) t

variable [Zero X]

abbrev Readout (m : Micro) (H b : ℝ) (z y n : X) : Prop :=
  |b| ≤ m.M ^ (0.01:ℝ) * H ∧
  Chart (late m H) (early m H) (m.peak^2) b (m.M ^ (-1.9:ℝ)*H^2) z y n

class KnifeAPI : Prop where
  cut
    {X : Type} [MetricSpace X] [Zero X] [CAT0 X]
    {Y : Type} [Lattice Y] [Ranked Y] [BT Y] [MetricSpace Y] [BTMetric Y] [BT.Flat Y]
    {m : Micro} {s H R b : ℝ} {f : X → Y} {z y n : X} {E : ℝ → Y} {u v : Y} :
    Regime m s H R → Panel f → Ladder m H (4*R) (f 0) (f z) E →
    Readout m H b z y n → Near m H u (f y) → Near m H v (f n) →
    Spike m s H R (f 0) (E s)
      (report m s b (late m H) u) (report m s b (early m H) v)

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
