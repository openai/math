module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Slice
import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Stability of slicing

Use the extra jiggle variable to estimate movement from a tiny
step even when the two coupons may be different. For interior
affine motions the common token controls both outer values
directly; the actual tests then vary convexly, thanks to the
one-sided lattice interpolation bounds from the projections.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open Set

structure Chord (i j a t : ℝ) : Prop where
  left : i ∈ span
  right : j ∈ span
  parameter : t ∈ Icc 0 1
  eq : (1-t)*i + t*j = a

lemma Chord.center {i j a t} (h : Chord i j a t) : a ∈ span := by
  rw [← h.eq]
  exact convex_Icc _ _ h.left h.right (sub_nonneg.mpr h.parameter.2) h.parameter.1
    (by ring)

lemma Linear.chord {f} (hf : Linear f) {i j a t} (h : Chord i j a t) :
    (1-t) * f i + t * f j = f a := by
  obtain ⟨_,_,g⟩ := hf
  rw [g i h.left, g j h.right, g a h.center, ← h.eq]
  ring

namespace Slice

variable {m : Micro} {s H R k : ℝ} {Y : Type} [Lattice Y] [Ranked Y] [BT Y]
    {o E E' : Y} {x y : Slice Y}

structure Tiny (m : Micro) (H t : ℝ) (x y : Slice Y) : Prop where
  u : Blur (reserve m) (microstep m * (H*t)) x.u y.u
  v : Blur (reserve m) (microstep m * (H*t)) x.v y.v
  d : |x.d - y.d| ≤ tolerance m * H * t

lemma Tiny.symm {t} (h : Tiny m H t x y) : Tiny m H t y x :=
  ⟨h.u.symm, h.v.symm, (abs_sub_comm ..).trans_le h.d⟩

private lemma Valid.chop (hx : Valid m s H R k o E x)
    (hy : Valid m s H R k o E' y) {t} (ht : 0 ≤ t)
    (h : ∀ g, shift o (-R) ≤ g →
      |x.test o g 0 - y.test o g 0| ≤ 3 * tremor m s H * t) :
    Close R (premium m s) (allowance m * (H * t)) o
      (x.corrected m s R o) (y.corrected m s R o) := by
  refine Close.of_cost (premium_pos ..) (d := 3 * tremor m s H * t) ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right hx.regime.funded ht,
      mul_nonneg hx.regime.tremor_pos.le ht]
  · intro g hg
    rw [hx.corrected_cost hg, hy.corrected_cost hg]
    exact h g hg

variable [MetricSpace Y]

structure Affine (f : ℝ → Slice Y) : Prop where
  u {i j a t} : Chord i j a t → (f a).u ≤ interp (f i).u (f j).u t
  v {i j a t} : Chord i j a t → interp (f i).v (f j).v t ≤ (f a).v
  d {i j a t} : Chord i j a t → (1-t)*(f i).d + t*(f j).d = (f a).d

variable [BTMetric Y] [BT.Flat Y] {f : ℝ → Slice Y}

private lemma Affine.test (h : Affine f) (o g : Y) {i j a t} (ht : Chord i j a t) :
    (f a).test o g 0 ≤ (1-t) * (f i).test o g 0 + t * (f j).test o g 0 := by
  simp only [Slice.test, probe, shift_zero]
  refine (gap_mono_left (h.u ht) _).trans ((gap_anti_right ?_ _).trans
    (gap_interp _ _ _ _ ht.parameter))
  have := BT.cat Y
  refine le_inf ((BT.interp_mono inf_le_left inf_le_left t).trans (h.v ht)) (le_inf
    ((BT.interp_mono (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_left) t).trans
      (interp_self o t).le) ?_)
  refine (BT.interp_mono (inf_le_right.trans inf_le_right)
    (inf_le_right.trans inf_le_right) t).trans ?_
  rw [BT.interp_shift_shift _ _ ht.parameter.1 ht.parameter.2, interp_self, h.d ht]

lemma Affine.close (h : Affine f)
    (w : ∀ i ∈ span, Valid m s H R k o E (f i)) {t} (ht : t ∈ Icc 0 1) :
    Close R (premium m s) (allowance m * (H*t)) o
      ((f 0).corrected m s R o) ((f t).corrected m s R o) := by
  have hn := ht.1
  have hb := ht.2
  have z : (0:ℝ) ∈ span := ⟨by norm_num, by norm_num⟩
  have u : t ∈ span := ⟨by linarith, by linarith⟩
  apply (w _ z).chop (w _ u) ht.1
  intro g hg

  have hj : |(0:ℝ)| ≤ jig m H := by rw [abs_zero]; exact (w _ z).regime.jig_pos.le
  have v {i j a} (c : Chord i j a t) :
      (f a).test o g 0 - (f i).test o g 0 ≤ 3 * tremor m s H * t := by
    have p := (abs_le.mp ((w _ c.left).test_bound hg hj)).1
    have q := (abs_le.mp ((w _ c.right).test_bound hg hj)).2
    linarith only [h.test o g c, mul_le_mul_of_nonneg_left p hn, mul_le_mul_of_nonneg_left q hn,
      mul_nonneg hn (w _ z).regime.tremor_pos.le]
  rw [abs_sub_le_iff]
  exact ⟨v (j := t-1) ⟨u, ⟨by linarith, by linarith⟩, ht, by ring⟩,
    v (j := 1) ⟨z, ⟨by norm_num, by norm_num⟩, ht, by ring⟩⟩

private lemma test_interp (y : Slice Y) (o g : Y) (a : ℝ)
    {t} (ht : t ∈ Icc 0 1) :
    y.test o g (t*a) ≤ (1-t)*y.test o g 0 + t*y.test o g a := by
  unfold test probe
  have := BT.cat Y
  refine le_trans ?_ (gap_interp _ _ _ _ ht)
  rw [interp_self, BT.interp_shift_shift _ _ ht.1 ht.2, interp_self, mul_zero, zero_add]


private lemma Tiny.test (hy : Valid m s H R k o E' y)
    {t} (h : Tiny m H t x y) (ht : t ∈ Icc 0 1)
    {g} (hg : shift o (-R) ≤ g) :
    x.test o g 0 - y.test o g 0 ≤ 3 * tremor m s H * t := by
  have hm := hy.regime.massive
  have hh := hy.regime.height
  have hn := ht.1
  let d := microstep m * (H*t)
  have hd : 0 ≤ d := by unfold d; positivity
  let a := 2 * (microstep m * H)
  have da : 0 + 2*d = t*a := by unfold d a; ring
  have ig : shift (o ⊓ shift g y.d) (-d) ≤ o ⊓ shift g x.d := by
    rw [shift_inf,shift_shift]
    refine inf_le_inf (shift_le _ (neg_nonpos.mpr hd)) (shift_mono le_rfl ?_)
    have sm : tolerance m * H * t ≤ d := by
      growth unfold [tolerance,microstep] [hm,hh,hn]
    linarith only [(abs_le.mp h.d).1,sm]
  have q : x.test o g 0 ≤ y.test o g (t*a) + 2 * reserve m * d := by
    rw [← da]
    exact probe_blur h.u h.v ig _
  have small : 2 * reserve m * d ≤ tremor m s H * t := by
    growth unfold [microstep,tremor,jig]
      [hm,hh,hn,hy.regime.bank,reserve_pos m]
  have bound : |a| ≤ jig m H := by growth unfold [microstep,jig] [hm,hh]


  have i := (abs_le.mp (hy.test_bound hg bound)).2
  have j := (abs_le.mp (hy.test_bound hg (a := 0)
    (by rw [abs_zero]; exact hy.regime.jig_pos.le))).1
  linarith only [small,q,test_interp y o g a ht, mul_le_mul_of_nonneg_left i hn,
    mul_le_mul_of_nonneg_left j hn]

lemma Tiny.close (hx : Valid m s H R k o E x)
    (hy : Valid m s H R k o E' y)
    {t} (h : Tiny m H t x y) (ht : t ∈ Icc 0 1) :
    Close R (premium m s) (allowance m * (H*t)) o
      (x.corrected m s R o) (y.corrected m s R o) :=
  hx.chop hy ht.1 fun _ hg => abs_sub_le_iff.mpr ⟨h.test hy ht hg, h.symm.test hx ht hg⟩

end Slice

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
