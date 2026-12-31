module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Spot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.BundleMove
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-! Isomorphism on windows from the Spot criterion. -/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : R.G} {v : R.Place} {L M : Form P}

private theorem Spot.shifted (h : Spot v L M) {a b : ℝ} (hab : a ≤ b) :
    IsLUB {M.shift v a, L.shift v b} (M.shift v b) := by
  refine ⟨by simp [upperBounds, Form.shift_mono v le_rfl hab, h.1], fun U hu => ?_⟩
  simp [upperBounds] at hu
  rw [← Form.shift_le_shift (v := v) (a := -b), Form.shift_shift, add_neg_cancel,
    Form.shift_zero]
  apply (h.2 (a + -b) (by linarith)).2
  simp [upperBounds]
  constructor
  · rw [← Form.shift_shift]
    exact Form.shift_mono v hu.1 le_rfl
  · simpa using Form.shift_mono v hu.2 (le_refl (-b))

-- As in TwistAway
private theorem iso_of_epic {X Y : R.C} [IsTorsion X] {f : Mor X Y}
    (hf : f.Epic) (e : R.deg X = R.deg Y) : f.IsIso := by
  rw [R.deg_exact ⟨f.ker.incl_monic, f.exact_ker, hf⟩, add_eq_right] at e
  exact (f.exact_ker.monic_iff.mpr ((R.deg_eq_zero.mp e).eq_from _)).isIso hf

variable {A B : R.Bundle} (e : IsoA A.gen B.gen) (f : Mor A.obj B.obj)

private theorem Spot.ranges (h : Spot v (A.form.reframe e) B.form)
    (hf : A.map B f = e.hom) {a b : ℝ} (hab : a ≤ b) :
    (v.trans a b B.obj).range ⊔ ((v.shift b).map f).range = ⊤ := by
  have hub := h.shifted hab
  rw [← Form.shift_reframe, A.shift_form, B.shift_form, B.shift_form] at hub
  let Y := B.shift v b
  have hl := Y.shadow_lub (hub.1 (by simp)) (hub.1 (by simp)) hub
  have hs := (Y.shadow_reframe (A.shift v b) e _ ((v.map_shift_map b A B f).trans hf)).2
  have ht := (Y.shadow_reframe (B.shift v a) (.refl _) _ (v.map_trans hab B)).2
  rw [Form.reframe_refl] at ht
  rw [ht, hs] at hl
  exact hl.symm.trans Y.shadow_self

theorem Spot.reduced (h : Spot v (A.form.reframe e) B.form)
    (hf : A.map B f = e.hom) (a b : ℝ) :
    ((v.reduce a b).map f).IsIso := by
  have hr : R.rk A.obj = R.rk B.obj :=
    R.rank_iso ((A.iso.trans e).trans B.iso.symm)
  refine iso_of_epic ?_ (by rw [Place.deg_reduce, Place.deg_reduce, hr])
  rcases le_total a b with hab | hab
  · have he := congrArg (v.proj a b B.obj).push (h.ranges e f hf hab)
    rw [Mor.push_top, (v.proj_epic a b B.obj).range, Mor.push_sup, ← Mor.range_seq, v.trans_proj,
      Mor.range_zero, bot_sup_eq, ← Mor.range_seq, v.proj_nat,
      (v.proj_epic a b A.obj).range_seq] at he
    exact Mor.epic_iff_range.mpr he
  · have z := v.reduce_isZero hab B.obj
    exact ((v.reduce a b).map f).exact_range.epic_iff.mpr (z.eq_from _)

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
