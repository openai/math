module

public import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.BTBasic
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Sandwich and slope criteria

To verify that a prism sends F to x, it suffices to check the
strip sandwich (window by window). The lower inequality means
that each floor-truncation of x is an upper bound in the definition.
So for the lub we just need to check minimal rank among upper bounds
(meets stay upper bounds). For this it suffices that calls have
slope bounded by the score, which follows from the upper sandwich.

This argument also shows the same radial laws for any two images
of F, even through different prisms.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Set MeasureTheory

variable {X Y : Type*} [Lattice X] [Ranked X] [BT X] [Lattice Y] [Ranked Y] [BT Y]

omit [BT X] in
theorem gap_drop (x : X) {y z : X} (hyz : y ≤ z) :
    gap x y - gap x z = rk ((x ⊔ y) ⊓ z) - rk y := by
  have k := gap_eq (x ⊔ y) z
  rw [gap, sup_assoc, sup_eq_right.mpr hyz] at k
  rw [gap_eq, gap_eq]
  linarith

/-- The gap can't stay above a positive constant. -/
theorem nonpos_of_le_gap_shift {a c : ℝ} {o x : X} (h : ∀ t, a ≤ t → c ≤ gap x (shift o t)) :
    c ≤ 0 := by
  by_contra! hc
  have k : IntegrableOn (fun _ : ℝ => c) (Ici (max a 0)) := by
    refine Integrable.mono_nonneg ((BT.integrable_gap o x).mono_set
      (Ici_subset_Ici.mpr (le_max_right a 0))) aestronglyMeasurable_const
      (.of_forall fun _ => hc.le) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact h t ((le_max_left ..).trans ht)
  simp [integrableOn_const_iff, Real.volume_Ici, hc.ne'] at k

/-- Compare gaps if their drops are bounded in opposite ways by one profile. -/
theorem gap_le_of_drop {o x : X} {p y : Y} (f : ℝ → ℝ) {a : ℝ}
    (h : ∀ ⦃s t⦄, a ≤ s → s < t →
      gap x (shift o s) - gap x (shift o t) ≤ (t-s) * f s)
    (k : ∀ ⦃s t⦄, a ≤ s → s < t →
      (t-s) * f t ≤ gap y (shift p s) - gap y (shift p t)) :
    gap x (shift o a) ≤ gap y (shift p a) := by
  refine sub_nonpos.mp (nonpos_of_le_gap_shift (a := a) (o := o) (x := x) fun t ht => ?_)
  let g s := gap x (shift o s) - gap y (shift p s)
  refine (le_of_costed_drop g f ht ?_).trans (sub_le_self _ (gap_nonneg ..))
  intro s u hs hu _
  dsimp only [g]
  linarith [h hs hu, k hs hu]

/-- Comparing rank from mixed gaps. -/
theorem rk_sub_le_of_mixed {o x : X} {p y : Y}
    (mass : BT.mass X = BT.mass Y)
    (h : ∀ s, gap x (shift o s) ≤ gap y (shift p s)) :
    rk x - rk o ≤ rk y - rk p := by
  refine sub_nonpos.mp (nonpos_of_le_gap_shift (a := 0) (o := y) (x := p) fun t _ => ?_)
  have hx := gap_sub_gap_swap x (shift o (-t))
  have hy := gap_sub_gap_swap y (shift p (-t))
  rw [rk_shift, mass] at hx
  rw [rk_shift, gap_shift_left, neg_neg] at hy
  linarith [h (-t), gap_nonneg (shift o (-t)) x]

namespace Prism

variable {L : Type*} [CompleteLattice L] [Ranked L]
  {o x : X} {p y : Y} {R : Prism L o} {Q : Prism L p}
  {F : Score L} {s t : ℝ}

private lemma lower_of_le (hst : s ≤ t)
    (h : R.strip s t (F.ge t) ≤ x ⊔ shift o s) :
    (t-s) * rk (F.ge t) ≤ gap x (shift o s) - gap x (shift o t) := by
  rw [gap_drop x (shift_mono le_rfl hst)]
  have k := rk_mono (le_inf h (R.strip_le hst _))
  rw [R.rk_strip hst] at k
  linarith

private lemma upper_of_le (hst : s ≤ t)
    (h : (x ⊔ shift o s) ⊓ shift o t ≤ R.strip s t (F.gt s)) :
    gap x (shift o s) - gap x (shift o t) ≤ (t-s) * rk (F.gt s) := by
  rw [gap_drop x (shift_mono le_rfl hst)]
  have k := rk_mono h
  rw [R.rk_strip hst] at k
  linarith

lemma Sends.drop_lower (hx : R.Sends F x) (hst : s ≤ t) :
    (t-s) * rk (F.ge t) ≤ gap x (shift o s) - gap x (shift o t) :=
  lower_of_le hst (hx.strip_le ..)

/-- Sandwich by strips at all windows. -/
structure Sandwich (R : Prism L o) (F : Score L) (x : X) : Prop where
  lo ⦃s t : ℝ⦄ : s < t → R.strip s t (F.ge t) ≤ x ⊔ shift o s
  hi ⦃s t : ℝ⦄ : s < t → (x ⊔ shift o s) ⊓ shift o t ≤ R.strip s t (F.gt s)

theorem Sends.sandwich [RankCC X] (hx : R.Sends F x) : R.Sandwich F x :=
  ⟨fun _ _ _ => hx.strip_le .., fun _ _ h => hx.clip_le h.le⟩

theorem Sandwich.sends (hx : R.Sandwich F x) : R.Sends F x := by
  intro a
  have hu : x ⊔ shift o a ∈ upperBounds (Set.range fun b => R.strip a b (F.ge b)) := by
    rintro _ ⟨b, rfl⟩
    rcases lt_or_ge a b with h|h
    · exact hx.lo h
    dsimp only
    rw [R.strip_le_case h]
    exact le_sup_right
  refine ⟨hu, ?_⟩
  intro z hz
  let y := z ⊓ (x ⊔ shift o a)
  have low b : R.strip a b (F.ge b) ≤ y :=
    le_inf (hz (mem_range_self b)) (hu (mem_range_self b))
  have ya : shift o a ≤ y := (R.le_strip ..).trans (low a)
  have h : gap x (shift o a) ≤ gap y (shift o a) := by
    apply gap_le_of_drop (fun s => rk (F.gt s))
    · exact fun _ _ _ hst => upper_of_le hst.le (hx.hi hst)
    · intro s t hs hst
      refine (mul_le_mul_of_nonneg_left (rk_mono (F.gt_le_ge t))
        (sub_nonneg.mpr hst.le)).trans (lower_of_le (R := R) hst.le ?_)
      rw [← R.sup_strip_left hs]
      exact sup_le_sup_right (low t) _
  rw [gap_eq, gap_eq, sup_eq_left.mpr ya, sub_le_sub_iff_right] at h
  exact (eq_of_le_of_rk_ge inf_le_right h).ge.trans inf_le_left


namespace Sandwich

lemma drop_upper (hx : R.Sandwich F x) (hst : s < t) :
    gap x (shift o s) - gap x (shift o t) ≤ (t-s) * rk (F.gt s) :=
  upper_of_le hst.le (hx.hi hst)


private theorem gap_le (hx : R.Sandwich F x) (hy : Q.Sandwich F y) (s : ℝ) :
    gap x (shift o s) ≤ gap y (shift p s) :=
  gap_le_of_drop (fun s => rk (F.ge s))
    (fun _ _ _ h => (hx.drop_upper h).trans (mul_le_mul_of_nonneg_left
      (rk_mono (F.gt_le_ge _)) (sub_nonneg.mpr h.le)))
    (fun _ _ _ h => hy.sends.drop_lower h.le)

theorem gap_radial (hx : R.Sandwich F x) (hy : Q.Sandwich F y) (s : ℝ) :
    gap x (shift o s) = gap y (shift p s) :=
  le_antisymm (hx.gap_le hy s) (hy.gap_le hx s)

theorem rk_radial (hx : R.Sandwich F x) (hy : Q.Sandwich F y) :
    rk x - rk o = rk y - rk p := by
  have m := R.mass.trans Q.mass.symm
  exact le_antisymm (rk_sub_le_of_mixed m (hx.gap_le hy))
    (rk_sub_le_of_mixed m.symm (hy.gap_le hx))

theorem gap_radial' (hx : R.Sandwich F x) (hy : Q.Sandwich F y) (s : ℝ) :
    gap o (shift x s) = gap p (shift y s) := by
  rw [gap_shift_right, gap_shift_right]
  have h := gap_sub_gap_swap x (shift o (-s))
  have k := gap_sub_gap_swap y (shift p (-s))
  rw [rk_shift, R.mass, hx.gap_radial hy] at h
  rw [rk_shift, Q.mass] at k
  linarith [hx.rk_radial hy]

theorem d₂_radial (hx : R.Sandwich F x) (hy : Q.Sandwich F y) :
    d₂ x o = d₂ y p := by
  simp only [d₂, hx.gap_radial hy, hx.gap_radial' hy]

theorem displacement_radial (hx : R.Sandwich F x) (hy : Q.Sandwich F y) :
    displacement o x = displacement p y := by
  simp only [displacement, hx.gap_radial hy]

end OAI.NumberTheory.Langlands.Prism.Sandwich

namespace OAI.NumberTheory.Langlands.Prism

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {o : X}
  {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {R : Prism L o} {F : Score L} {x : X}

theorem Sandwich.sup_constant (hx : R.Sandwich F x) (a : ℝ) :
    R.Sandwich (F ⊔ .constant a) (x ⊔ shift o a) := by
  constructor
  · intro s t h
    rw [Score.ge_sup, Score.ge_constant]
    split_ifs with k
    · exact (R.strip_le h.le _).trans
        (((shift_mono le_rfl k).trans le_sup_right).trans le_sup_left)
    rw [sup_bot_eq]
    exact (hx.lo h).trans (sup_le_sup_right le_sup_left _)
  · intro s t h
    rw [Score.gt_sup, Score.gt_constant]
    split_ifs with k
    · rw [sup_top_eq, R.strip_top h.le]
      exact inf_le_right
    rw [sup_bot_eq, sup_assoc, sup_eq_right.mpr (shift_mono le_rfl (not_lt.mp k))]
    exact hx.hi h

theorem Sandwich.inf_constant (hx : R.Sandwich F x) (a : ℝ) :
    R.Sandwich (F ⊓ .constant a) (x ⊓ shift o a) := by
  constructor
  · intro s t h
    rw [Score.ge_inf, Score.ge_constant]
    split_ifs with k
    · rw [inf_top_eq, inf_comm, inf_sup_assoc_of_le _ (shift_mono le_rfl (h.le.trans k))]
      exact le_inf ((R.strip_le h.le _).trans (shift_mono le_rfl k)) (hx.lo h)
    rw [inf_bot_eq, strip_bot]
    exact le_sup_right
  · intro s t h
    rw [Score.gt_inf, Score.gt_constant]
    split_ifs with k
    · rw [inf_top_eq]
      exact (inf_le_inf (sup_le_sup_right inf_le_left _) le_rfl).trans (hx.hi h)
    · refine inf_le_left.trans (le_trans (sup_le ?_ le_rfl) (R.le_strip ..))
      exact inf_le_right.trans (shift_mono le_rfl (not_lt.mp k))

theorem Sends.sup_constant [RankCC X] (hx : R.Sends F x) (a : ℝ) :
    R.Sends (F ⊔ .constant a) (x ⊔ shift o a) :=
  (hx.sandwich.sup_constant a).sends

theorem Sends.inf_constant [RankCC X] (hx : R.Sends F x) (a : ℝ) :
    R.Sends (F ⊓ .constant a) (x ⊓ shift o a) :=
  (hx.sandwich.inf_constant a).sends

end OAI.NumberTheory.Langlands.Prism
