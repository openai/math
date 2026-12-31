module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Ghost
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Tip inequalities and rotating sums

Exact modulo base-negligible errors. G17b.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Analysis.Langlands

open Logic.Langlands.Pulse UFrame


variable [Scope] [Clock]

/-- No first-order increase if the objective is maximal.
We test all internal slopes in [0,1]. -/
lemma tip {x y : ∀ [Tick], ℝ}
    (mx : Moderate base (ink x)) (my : Moderate base (ink y))
    (h : ∀ t : ∀ [Tick], ℝ, Often (0 ≤ t ∧ t ≤ 1) →
      2 * ink t * ink x ≤ ink t * (ink t * ink y)) :
    ink x ≤ 0 := by
  by_contra! hp
  have p : 0 < glim x := (trim_mono base).reflect_lt ((map_zero _).trans_lt hp)
  let d : ∀ [Tick], ℝ := 1 + x + |y|
  let t : ∀ [Tick], ℝ := x / d
  have t0 : 0 ≤ glim t := by pulse [p] with px; positivity
  have t1 : glim t ≤ 1 := by
    pulse [p] with px
    rw [div_le_one (by positivity)]
    linarith [abs_nonneg y]
  have mt : Moderate base (glim t) := moderate_one.of_le t0 t1
  have md : Moderate base (ink d) := by
    unfold d; rw [ink_add, ink_add, ink_one, ink_abs]
    exact (moderate_one.add mx).add my.abs
  have eqn : ink t * ink d = ink x := by
    rw [← ink_mul mt (moderate_ink.mp md)]
    apply ink_congr; pulse [p] with px
    exact div_mul_cancel₀ _ (by positivity)
  have lt : ink y < ink d := by
    rw [show ink d = 1 + ink x + |ink y| from by
      unfold d; rw [ink_add, ink_add, ink_one, ink_abs]]
    linarith [le_abs_self (ink y)]
  have pt : 0 < ink t := (ink_nonneg t0).lt_of_ne (by
    intro e; rw [← e, zero_mul] at eqn; exact hp.ne eqn)
  have dec : ink t * ink y < 2 * ink x :=
    ((mul_lt_mul_of_pos_left lt pt).trans_eq eqn).trans (by linarith)
  exact (mul_lt_mul_of_pos_left dec pt).not_ge ((by ring : ink t * (2 * ink x) =
    2 * ink t * ink x).trans_le (h t (by pulse [t0,t1] with h g; exact ⟨h,g⟩)))

lemma part_moderate {t : ∀ [Tick], ℝ} (ht : Often (0 ≤ t ∧ t ≤ 1)) :
    Moderate base (glim t) :=
  moderate_one.of_le (by pulse [ht] with h; exact h.1) (by pulse [ht] with h; exact h.2)

variable {X : ∀ [Tick], Type*} [∀ [Tick], MetricSpace X] [∀ [Tick], Zero X]
  [∀ [Tick], CAT0Cone X] {x y z : ∀ [Tick], X}

lemma part_dot (hx : Tame x) (hy : Tame y)
    {t : ∀ [Tick], ℝ} (ht : Often (0 ≤ t ∧ t ≤ 1)) :
    dot (dilate t x) y = ink t * dot x y := by
  rw [dot, dot, ← ink_mul (part_moderate ht) (moderate_ink.mp (hx.mdot hy))]
  apply ink_congr; pulse [ht] with h; exact pairing_dilate _ _ h.1

lemma part_tame (hx : Tame x) {t : ∀ [Tick], ℝ} (ht : Often (0 ≤ t ∧ t ≤ 1)) :
    Tame (dilate t x) := by
  refine hx.self.of_le (gap_nonneg _ _) (ink_le ?_)
  pulse [ht] with h
  rw [dist_dilate_zero _ h.1]; exact mul_le_of_le_one_left dist_nonneg h.2

variable [∀ [Tick], Add X] [∀ [Tick], SectorPlus X]

private lemma turn (x y z : ∀ [Tick], X) :
    2 * (dot z (x+y) - dot z y) ≤
      dot z z + 2 * (dot (y+z) x - dot y x) := by
  have h := gap2_nonneg (x+(y+z)) (x+y)
  rw [gap2_eq, dot_plus, dot_plus, dot_plus] at h
  linarith only [h, dot_super x (y+z) (x+y), dot_super y z (x+y),
    dot_plus_left x y, dot_plus_right x y, dot_comm x y, dot_comm y z,
    dot_comm x (y+z), dot_comm x (x+y), dot_comm y (x+y)]

/-- To upper bound pairing of an addition, transfer the test vector
to the second summand. -/
lemma tilt (hx : Tame x) (hy : Tame y) (hz : Tame z)
    {r : ∀ [Tick], ℝ} (hr : Moderate base (ink r))
    (h : ∀ t : ∀ [Tick], ℝ, Often (0 ≤ t ∧ t ≤ 1) →
      dot (y + dilate t z) x ≤ dot y x + ink t * ink r) :
    dot (x+y) z ≤ ink r + dot y z := by
  rw [dot_comm (x+y), dot_comm y, ← sub_nonpos, dot, dot, ← ink_add, ← ink_sub]
  refine tip ?_ (hz.mdot hz) ?_
  · rw [ink_sub, ink_add]
    exact (hz.mdot (hx.plus hy)).sub (hr.add (hz.mdot hy))
  intro t ht
  rw [ink_sub, ink_add]
  change 2 * _ * (dot z (x+y) - (ink r + dot z y)) ≤ _ * (_ * dot z z)
  have a := turn x y (dilate t z)
  rw [part_dot hz (hx.plus hy) ht, part_dot hz hy ht,
    part_dot hz (part_tame hz ht) ht, dot_comm z (dilate t z), part_dot hz hz ht] at a
  linarith only [a, h t ht]

lemma rotate (hx : Tame x) (hy : Tame y) (hz : Tame z)
    (e : dot (y+z) x = dot y x + dot z x) :
    dot (x+y) z = dot x z + dot y z := by
  refine le_antisymm (tilt hx hy hz (hx.mdot hz) ?_) (dot_super x y z)
  intro t ht
  have hs : Often (0 ≤ 1 - t ∧ 1 - t ≤ 1) := by
    pulse [ht] with h; exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
  have f : Hazy (y + dilate t z + dilate (1-t) z) (y+z) := by
    apply hazy_of_eq; pulse [ht,hs] with h g
    rw [SectorPlus.plus, SectorPlus.plus, coneAdd_flow _ _ h.1 g.1,
      add_sub_cancel, one_dilate, SectorPlus.plus]
  have a := dot_super (y+dilate t z) (dilate (1-t) z) x
  rw [f.gsubst_dot hx, part_dot hz hx hs, ink_sub, ink_one, e] at a
  change _ ≤ _ + _ * dot x z
  rw [dot_comm x z]
  linarith only [a]

lemma assoc (hx : Tame x) (hy : Tame y) (hz : Tame z)
    (e : dot (y+z) x = dot y x + dot z x) :
    Hazy (x+y+z) (x+(y+z)) := by
  have f := rotate hx hy hz e
  have h : dot (x+y) x + dot (x+y) y + (dot z x + dot z y) +
      dot z (x+y+z) ≤ dot (x+(y+z)) (x+y+z) := by
    linarith only [dot_super (x+y) z x, dot_super (x+y) z y,
      dot_comm x (x+y+z), dot_comm y (x+y+z),
      dot_super y z (x+y+z), dot_super x (y+z) (x+y+z)]
  rw [dot_plus_left, dot_plus_right, dot_comm z (x+y+z), dot_plus_right] at h
  refine hazy_gap2.mpr (le_antisymm ?_ (gap2_nonneg _ _))
  rw [gap2_comm, gap2_eq, dot_plus, dot_plus, dot_plus, dot_plus]
  linarith only [h, e, f, dot_comm x (y+z), dot_comm x y, dot_comm x z, dot_comm y z]

lemma hazy_comm (x y : ∀ [Tick], X) : Hazy (x+y) (y+x) := by
  apply hazy_of_eq; pulse; rw [SectorPlus.plus, SectorPlus.plus, coneAdd_comm]

/-- Regrouping when total pairing achieves the sum of pairings. -/
lemma regroup {a b c d : ∀ [Tick], X}
    (ha : Tame a) (hb : Tame b) (hc : Tame c) (hd : Tame d)
    (e : dot (c+d) (a+b) ≤ dot a c + dot b c + (dot a d + dot b d)) :
    Hazy (a+b+(c+d)) (a+c+(b+d)) := by
  have ec := dot_super a b c
  have ed := dot_super a b d
  have all := dot_super c d (a+b)
  have h : dot (c+d) (a+b) = dot c (a+b) + dot d (a+b) := by
    rw [dot_comm c (a+b), dot_comm d (a+b)] at all ⊢
    linarith only [e,ec,ed,all]
  have both : dot (a+b) c = dot a c + dot b c ∧ dot (a+b) d = dot a d + dot b d := by
    rw [dot_comm c (a+b), dot_comm d (a+b)] at all
    constructor <;> linarith only [e,ec,ed,all]
  refine ((assoc (ha.plus hb) hc hd h).symm.trans (hazy_comm _ d)).trans ?_
  have u : Hazy (a+b+c) (b+(c+a)) :=
    ((hazy_comm _ _).trans (assoc hc ha hb both.1).symm).trans (hazy_comm _ _)
  have k : dot (b+(c+a)) d = dot b d + dot (c+a) d := by
    refine le_antisymm ?_ (dot_super _ _ _)
    rw [← u.gsubst_dot hd, rotate (ha.plus hb) hc hd h, both.2]
    linarith only [dot_super c a d]
  refine (((Hazy.refl d).plus u).trans (assoc hd hb (hc.plus ha) k).symm).trans ?_
  exact (hazy_comm _ _).trans ((hazy_comm _ _).plus (hazy_comm _ _))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
