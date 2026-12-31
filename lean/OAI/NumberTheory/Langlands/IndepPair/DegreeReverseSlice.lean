module

public import OAI.NumberTheory.Langlands.DegreeReverse
public import OAI.NumberTheory.Langlands.IndepPair.PairSlice
public import OAI.NumberTheory.Langlands.IndepPair.DegreeTensor

/-!
# Reverse grid yields rectangle formula and convolution

See P1 measurements reverse grid. The hypotheses persist on slicing on the left.
We have seen that the upper bound for calls persists, via pinning. This works
with separate cut tilts as well (lift the references on the left), so we also
get upper bounds for cylinder degrees on the right by the same pinning lemma.

To check these right-cylinder bounds on a slice are exact: in a chain of slices,
the predicted values add up to the global prediction, which is exact by hypothesis.
The actual values add up to at least as much by supermodularity; thus all are exact.

In particular on an initial slice the right cylinders are just rectangles. Thus
we have enough to apply the forward HN lemma.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.IndepPair

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]
  (P : IndepPair L M N)
  {D : Degree L} {E : Degree M} {H : Degree N}
  {a b : L}

omit [CutOK M] in
theorem cylinders_sliceLeft (hab : a ≤ b) (J : CutTilt L) (K : CutTilt M) :
    (P.cylinders J K).refMap (RankIcc.cut (P.left_mono hab)) =
      (P.sliceLeft hab).cylinders (J.refMap (RankIcc.cut hab)) K := by
  have l : RankIcc.cut (P.left_mono hab) ∘ P.left =
      (P.sliceLeft hab).left ∘ RankIcc.cut hab := by
    ext x
    simp
  have r : RankIcc.cut (P.left_mono hab) ∘ P.right = (P.sliceLeft hab).right := by
    ext y
    simp [val_right_sliceLeft, rect, inf_comm]
  simp only [cylinders, CutTilt.refMap_append, ← CutTilt.refMap_comp, l, r]

variable {P}

namespace Reverse

variable (h : P.Reverse D E H)
include h

theorem slice_tiltUpper (hab : a ≤ b) (ha : D a ≠ ⊥) (hb : D b ≠ ⊥)
    {J : CutTilt (RankIcc hab)} {K : CutTilt M}
    (hj : J.Uses fun x => D.slice hab ha hb x ≠ ⊥)
    (hk : K.Uses fun y => E y ≠ ⊥) :
    (P.sliceLeft hab).TiltUpper (D.slice hab ha hb) E
      (H.slice (P.left_mono hab) (h.left_ne_bot ha) (h.left_ne_bot hb)) J K := by
  let J' := J.refMap RankIcc.val
  have hj' : J'.Uses fun x => D x ≠ ⊥ :=
    (CutTilt.uses_refMap ..).mpr (hj.mono fun x => (D.slice_ne_bot_iff ..).mp)
  have e : J'.refMap (RankIcc.cut hab) = J := by
    unfold J'
    rw [← CutTilt.refMap_comp,
      show RankIcc.cut hab ∘ RankIcc.val = id by funext; simp, CutTilt.refMap_id]
  have u := (h.tilt hj' hk).slice_callUpper hab
    ((J'.add_degree_ne_bot ..).mpr ha) ((J'.add_degree_ne_bot ..).mpr hb)
  rw [CutTilt.slice_add_degree _ _ _ ha hb,
    CutTilt.slice_add_degree _ _ _ (h.left_ne_bot ha) (h.left_ne_bot hb),
    P.cylinders_sliceLeft, e] at u
  exact u

private theorem slice_right_le (hab : a ≤ b) (ha : D a ≠ ⊥) (hb : D b ≠ ⊥)
    {y : M} (hy : E y ≠ ⊥) :
    H.slice (P.left_mono hab) (h.left_ne_bot ha) (h.left_ne_bot hb)
        ((P.sliceLeft hab).right y) ≤
      E y * ↑(rk (⊤ : RankIcc hab)) + D.slice hab ha hb ⊤ * ↑(rk y) :=
  (pinUpper_of_tilt fun _ =>
    (h.slice_tiltUpper hab ha hb (by simp) (by simp [CutTilt.pin,hy])).swap).left_le

theorem rect_ne_bot (ha : D a ≠ ⊥) {y} (hy : E y ≠ ⊥) : H (P.rect a y) ≠ ⊥ :=
  (H.finite_sup_inf (h.left_ne_bot ha) (h.swap.left_ne_bot hy)).2

private theorem slice_right_ge (hab : a ≤ b) (ha : D a ≠ ⊥) (hb : D b ≠ ⊥)
    {y : M} (hy : E y ≠ ⊥) :
    H (P.rect b y) - H (P.rect a y) ≤
      H.slice (P.left_mono hab) (h.left_ne_bot ha) (h.left_ne_bot hb)
        ((P.sliceLeft hab).right y) := by
  have hs := H.supermod (P.rect b y) (P.left a)
  have ei : P.rect b y ⊓ P.left a = P.rect a y := by
    rw [← rect_top, rect_inf_rect, inf_eq_right.mpr hab, inf_top_eq]
  have hu := (H.finite_sup_inf (h.rect_ne_bot hb hy) (h.left_ne_bot ha)).1
  rw [ei, ← H.coe_of_ne_bot (h.rect_ne_bot hb hy), ← H.coe_of_ne_bot (h.left_ne_bot ha),
    ← H.coe_of_ne_bot hu, ← H.coe_of_ne_bot (h.rect_ne_bot ha hy),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hs
  rw [Degree.slice_apply, val_right_sliceLeft, ← H.coe_of_ne_bot (h.rect_ne_bot hb hy),
    ← H.coe_of_ne_bot (h.left_ne_bot ha), ← H.coe_of_ne_bot hu,
    ← H.coe_of_ne_bot (h.rect_ne_bot ha hy),
    ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith only [hs]

theorem rectRule : P.RectRule D E H := by
  intro x y hx hy
  let f (a : L) := (H (P.rect a y)).toReal -
    ((D a).toReal * rk y + (E y).toReal * rk a)
  have anti {a b} (ha : D a ≠ ⊥) (hb : D b ≠ ⊥) (hab : a ≤ b) : f b ≤ f a := by
    have hs := (h.slice_right_ge hab ha hb hy).trans (h.slice_right_le hab ha hb hy)
    rw [RankIcc.rk_eq, Degree.slice_apply, RankIcc.val_top,
      ← H.coe_of_ne_bot (h.rect_ne_bot hb hy), ← H.coe_of_ne_bot (h.rect_ne_bot ha hy),
      ← D.coe_of_ne_bot hb, ← D.coe_of_ne_bot ha, ← E.coe_of_ne_bot hy,
      ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul,
      ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hs
    unfold f
    linarith only [hs]
  have ft : f ⊤ = 0 := by
    unfold f
    rw [sub_eq_zero, top_rect, ← EReal.coe_eq_coe_iff, EReal.coe_add, EReal.coe_mul,
      EReal.coe_mul, H.coe_of_ne_bot (a := P.right y) (h.swap.left_ne_bot hy),
      D.coe_of_ne_bot D.top_ne_bot, E.coe_of_ne_bot hy]
    exact h.right_eq hy
  have fb : f ⊥ = 0 := by simp [f]
  have fx : f x = 0 := le_antisymm ((anti D.bot_ne_bot hx bot_le).trans_eq fb)
      (ft.symm.trans_le (anti hx D.top_ne_bot le_top))
  rw [← H.coe_of_ne_bot (h.rect_ne_bot hx hy),
    ← D.coe_of_ne_bot hx, ← E.coe_of_ne_bot hy,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  exact sub_eq_zero.mp fx

theorem hn : H.hn = P.tensor D.hn E.hn := h.rectRule.hn h.callUpper

omit h in
private theorem diff (x y z : EReal) (hx : x ≠ ⊤) (hx' : x ≠ ⊥)
    (hy : y ≠ ⊤) (hy' : y ≠ ⊥) (hz : z ≠ ⊤) (hz' : z ≠ ⊥) (r s t : ℝ) :
    (x * ↑t + z * ↑r) - (y * ↑t + z * ↑s) =
      (x - y) * ↑t + z * ↑(r - s) := by
  rw [← EReal.coe_toReal hx hx', ← EReal.coe_toReal hy hy', ← EReal.coe_toReal hz hz']
  simp only [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  ring

theorem sliceLeft (hab : a ≤ b) (ha : D a ≠ ⊥) (hb : D b ≠ ⊥) :
    (P.sliceLeft hab).Reverse (D.slice hab ha hb) E
      (H.slice (P.left_mono hab) (h.left_ne_bot ha) (h.left_ne_bot hb)) where
  left x hx := by
    rw [Degree.slice_ne_bot_iff] at hx
    rw [Degree.slice_apply, RankIcc.rk_eq, Degree.slice_apply, val_left_sliceLeft,
      h.left_eq hx, h.left_eq ha,
      diff _ _ _ (D.ne_top _) hx (D.ne_top _) ha (E.ne_top _) E.top_ne_bot]
  right y hy := by
    refine le_trans ?_ (h.slice_right_ge hab ha hb hy)
    rw [h.rectRule b y hb hy, h.rectRule a y ha hy,
      diff _ _ _ (D.ne_top _) hb (D.ne_top _) ha (E.ne_top _) hy,
      RankIcc.rk_eq, Degree.slice_apply, RankIcc.val_top, add_comm]
  upper _ _ := h.slice_tiltUpper hab ha hb

end Reverse

end OAI.NumberTheory.Langlands.IndepPair
