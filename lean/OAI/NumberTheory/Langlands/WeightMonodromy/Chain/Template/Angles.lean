module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Template.Sector
public import OAI.NumberTheory.Langlands.WeightMonodromy.Activation

/-!
# Angles for one high home

Use template coordinates with drive near -1 and home near 0;
positive suffix cuts handle moments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Template

open Analysis.Langlands.Square MT

variable {X : ℝ} {t : Template X}

abbrev tailCut (t : Template X) (k j : ℕ) := Slots.suffix t.face t.coord k j

namespace Good

variable (ht : t.Good)
include ht

lemma sector_one : Sector t.face (t.anchor 1) :=
  ht.sector_anchor (by simpa using ht.big.one)

lemma drift_small : drift X ≤ 0.01 := by
  unfold drift
  linarith [ht.big.mul_ip_one (m := 500) (le_refl (1000:ℝ)) (by norm_num)]

lemma far_anchor {a} (ha : a ∈ t.anchor 1) : 1/2 ≤ t.coord a := by
  have hb := ht.coord_anchor ha
  norm_num only [Nat.cast_one] at hb
  have hr : 1 ≤ 1 / ratio X := (one_le_div ht.big.ratio_pos).mpr (ht.big.ip_one _)
  linarith [abs_le.mp hb, ht.drift_small]

lemma anchor_tail (k) : t.anchor 1 ⊆ t.tailCut k 0 := by
  intro a ha
  refine ⟨ht.sector_one.subset ha,?_⟩
  simpa using ht.far_anchor ha

lemma polar : Slots.Polar t.face t.drive t.home t.coord (2 / gap X) where
  affine := ⟨1 / gap X, -(t.θ / gap X), fun _ => by unfold coord; ring⟩
  D_ge := (one_le_div ht.big.gap_pos).mpr ((ht.big.ip_one _).trans (by norm_num))
  bound _ ha := div_le_div_of_nonneg_right (by
    linarith [ha.2.2, abs_le.mp ht.inside, ht.big.drift_pos]) ht.big.gap_pos.le
  far := by
    obtain ⟨a,ha⟩ := ht.sector_one.nonempty
    exact ⟨a,ht.sector_one.subset ha,ht.far_anchor ha⟩
  drive_sector := ht.sector_drive
  home_sector := ht.sector_home
  drive_coord _ ha := (ht.coord_drive ha).trans ht.drift_small
  home_coord _ ha := (ht.coord_home ha).trans ht.drift_small

lemma tail_eq (k j) :
    ∃ l, -1 ≤ l ∧ l ≤ 1 ∧ t.tailCut k j = {t.face} ×ˢ Set.Icc l 1 := by
  let r := 1/2 - j / (16*k : ℝ)
  have e (a) : r ≤ t.coord a ↔ r * gap X + t.θ ≤ a.2 :=
    (le_div_iff₀ ht.big.gap_pos).trans le_sub_iff_add_le
  refine ⟨max (-1) (r * gap X + t.θ),le_max_left ..,?_,?_⟩
  · obtain ⟨a,ha,hfar⟩ := ht.polar.far
    exact max_le (by norm_num) (((e a).mp
      ((sub_le_self _ (by positivity)).trans hfar)).trans ha.2.2)
  · ext a : 1
    change ((_ ∧ _ ∧ _) ∧ r ≤ t.coord a) ↔ (_ ∧ max _ _ ≤ a.2 ∧ _)
    rw [e,max_le_iff]
    tauto

lemma sector_tail (k j) : Sector t.face (t.tailCut k j) := by
  obtain ⟨_,lo,hi,he⟩ := ht.tail_eq k j
  exact ⟨_,_,lo,hi,le_rfl,he⟩

variable {k j : ℕ} {a b c : Angle}

omit ht in
lemma tail_high (hk : 0 < k) (hj : j ≤ 4*k) (ha : a ∈ t.tailCut k j) :
    1/4 ≤ t.coord a := by
  have e : j / (16*k : ℝ) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity : 0 < (16*k : ℝ))]
    linarith [show (j:ℝ) ≤ 4*k by exact_mod_cast hj]
  linarith [ha.2]

lemma tail_off (hk : 0 < k) (hj : j ≤ 4*k) :
    t.home ⊆ (t.tailCut k j)ᶜ := by
  intro a ha h
  linarith [tail_high hk hj h, abs_le.mp (ht.polar.home_coord a ha)]

lemma tail_sep (hk : 0 < k) (hj : j ≤ 4*k)
    (ha : a ∈ t.tailCut k j) (hb : b ∈ t.drive) : b.2 < a.2 := by
  have e : t.coord b < t.coord a := by
    linarith [tail_high hk hj ha, abs_le.mp (ht.polar.drive_coord b hb)]
  exact (sub_lt_sub_iff_right _).mp ((div_lt_div_iff_of_pos_right ht.big.gap_pos).mp e)

lemma tail_share (hk : 0 < k) (hj : j ≤ 4*k)
    (ha : a ∈ t.tailCut k j) (hb : b ∈ t.drive) (hc : c ∈ t.home)
    {u v : ℝ} (he : u + v = 1) (hc' : u*a.2 + v*b.2 = c.2) :
    1/10 ≤ v := by
  have e : u*t.coord a + v*t.coord b = t.coord c := by
    unfold coord
    rw [← hc']
    linear_combination -(t.θ / gap X) * he
  have h1 := tail_high hk hj ha
  have h2 := abs_le.mp (ht.polar.drive_coord b hb)
  have h3 := abs_le.mp (ht.polar.home_coord c hc)
  apply le_of_mul_le_mul_right _ (show 0 < t.coord a - t.coord b by linarith)
  linarith [congrArg (· * t.coord a) he]

end Good
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Template
