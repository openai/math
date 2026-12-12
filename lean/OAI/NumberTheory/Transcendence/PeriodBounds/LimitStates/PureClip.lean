module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.PureStep

/-!
More on clipping (D9). Partially adapting the preceding files (same credits).
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Obj

open Filter Set
open scoped Alphabet unitInterval

variable [Digit] {ι : Type*} {B : Batch ι}
variable [Arena.Facts]
variable {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

local notation "c" => anchor B X
local notation "A" => algebraMap ℝ (Ht B.U)

variable {l u : ℝ} {x y : Obj B X}

/-- Clipping the inputs to a shifted defect (D9). -/
lemma D_clip_shift (hx : x ≤ c u) (hy : c l ≤ y) (s : ℝ) (hs : s ≤ u-l) :
    D (shift x (-s)) y =
      D (shift x (-s) ⊔ c l) (y ⊓ c (u-s)) := by
  have m : shift x (-s) ⊔ c l ≤ c (u-s) :=
    sup_le (by simpa [sub_eq_add_neg] using shift_mono_left hx (-s))
      (anchor_mono (by linarith))
  rw [D_inf_right_of_le m, D_sup_left_of_le hy]

lemma profile_iff_length (hx : Band l u x) (r t : ℝ) :
    D x (c r) = A (1 - t) * D x (c l) ↔
      (x ⊓ c r).length = (c l).length + A t * (x.length - (c l).length) := by
  rw [D_via_inf, D_of_le hx.lower, map_sub, map_one]
  constructor <;> intro h <;> linear_combination -h

variable {a b s : ℝ}

omit [Digit] [Arena.Facts] in
private lemma ratio (al : l ≤ a) (au : a ≤ u) :
    ∃ t : I, (t : ℝ) = (a-l)/(u-l) ∧ l + t * (u-l) = a := by
  have h := sub_nonneg.mpr (al.trans au)
  refine ⟨⟨(a-l)/(u-l), div_nonneg (by linarith) h, div_le_of_le_mul₀ h zero_le_one
    (by linarith)⟩, rfl, ?_⟩
  dsimp
  rw [div_mul_cancel_of_imp (by intro; linarith), add_sub_cancel]

namespace PureOn

lemma length_inf_anchor (hx : PureOn l u x) (al : l ≤ a) (au : a ≤ u) :
    (x ⊓ c a).length = (c l).length + A ((a-l)/(u-l)) * (x.length - (c l).length) := by
  obtain ⟨t, r, e⟩ := ratio al au
  rw [← r, ← e, ← hx.geo_cold, length_geo]
  ring

lemma length_clip (hx : PureOn l u x) (al : l ≤ a) (ab : a ≤ b) (bu : b ≤ u) :
    (clip a b x).length = (c a).length + A ((b-a)/(u-l)) * (x.length - (c l).length) := by
  rw [clip_alt ab, length_sup, D_via_inf, inf_assoc,
    inf_eq_right.mpr (anchor_mono ab), hx.length_inf_anchor (al.trans ab) bu,
    hx.length_inf_anchor al (ab.trans bu),
    show (b-a)/(u-l) = (b-l)/(u-l) - (a-l)/(u-l) by ring, map_sub]
  ring

lemma cool (hx : PureOn l u x) (t : I) :
    PureOn l (l + t * (u-l)) (geo (c l) x t) := by
  refine of_cold ⟨le_add_of_nonneg_right
    (mul_nonneg t.2.1 (sub_nonneg.mpr hx.ordered)), le_geo le_rfl hx.lower t, ?_⟩
      (le_of_eq ?_)
  · rw [hx.geo_cold]
    exact inf_le_right
  · rw [length_geo, sq_comm, sq_geo_left, hx.cold]
    simp only [map_sub, map_add, map_mul]
    ring

lemma inf_anchor (hx : PureOn l u x) (al : l ≤ a) (au : a ≤ u) :
    PureOn l a (x ⊓ c a) := by
  obtain ⟨t,-,rfl⟩ := ratio al au
  rw [← hx.geo_cold]
  exact hx.cool t

lemma sup_anchor (hx : PureOn l u x) (al : l ≤ a) (au : a ≤ u) :
    PureOn a u (x ⊔ c a) := by
  obtain ⟨t,-,rfl⟩ := ratio al au
  rw [← hx.geo_hot]
  exact hx.warm t

lemma clip (hx : PureOn l u x) (al : l ≤ a) (ab : a ≤ b) (bu : b ≤ u) :
    PureOn a b (Obj.clip a b x) :=
  (hx.sup_anchor al (ab.trans bu)).inf_anchor ab bu

lemma shift_inf (hx : PureOn l u x) (hs : 0 ≤ s) (hs' : s ≤ u-l) :
    Obj.shift x s ⊓ c u = x ⊔ c (l+s) := by
  obtain ⟨t,-,e⟩ := ratio hs hs'
  rw [sub_zero, zero_add] at e
  rw [← e, ← hx.geo_hot, inf_comm, ← hx.geo_hot_shift]

lemma shift_sup (hx : PureOn l u x) (hs : 0 ≤ s) (hs' : s ≤ u-l) :
    Obj.shift x (-s) ⊔ c l = x ⊓ c (u-s) := by
  have e := congrArg (fun z => Obj.shift z (-s)) (hx.shift_inf hs hs')
  rw [Obj.shift_inf, Obj.shift_sup, shift_shift, add_neg_cancel, shift_zero, shift_anchor,
    shift_anchor, add_neg_cancel_right] at e
  exact e.symm

end PureOn

lemma D_shift_of_pure_left (hx : PureOn l u x) (hy : c l ≤ y) (h : y ≤ x)
    (hs : 0 ≤ s) (hs' : s ≤ u-l) :
    D (shift x (-s)) y =
      (x ⊓ c (u-s)).length - (y ⊓ c (u-s)).length := by
  rw [D_clip_shift hx.upper hy s hs', hx.shift_sup hs hs', D_of_le]
  exact inf_le_inf_right _ h

lemma D_shift_of_pure_right (hy : PureOn l u y) (hx : x ≤ c u) (h : y ≤ x)
    (hs : 0 ≤ s) (hs' : s ≤ u-l) :
    D (shift x (-s)) y =
      (x ⊔ c (l+s)).length - (y ⊔ c (l+s)).length := by
  rw [D_shift_bounce, ← D_inf_right_of_le hx, hy.shift_inf hs hs', D_via_sup,
    ← sup_assoc, sup_eq_left.mpr h]

lemma PureOn.clip_down (hx : PureOn l u x) (al : l ≤ a) (ab : a ≤ b)
    (hs : 0 ≤ s) (hs' : s ≤ u-b) :
    Obj.clip a b (Obj.shift x (-s)) = Obj.clip a b x := by
  rw [← clip_sup_eq (anchor_mono al), hx.shift_sup hs (by linarith),
    clip_inf_eq ab (anchor_mono (by linarith))]

lemma PureOn.clip_up (hx : PureOn l u x) (ab : a ≤ b) (bu : b ≤ u)
    (hs : 0 ≤ s) (hs' : s ≤ a-l) :
    Obj.clip a b (Obj.shift x s) = Obj.clip a b x := by
  rw [← clip_inf_eq ab (anchor_mono bu), hx.shift_inf hs (by linarith),
    clip_sup_eq (anchor_mono (by linarith))]

lemma PureOn.clip_eq (hx : PureOn l u x)
    (h : ∀ s : ℝ, 0 < s → Obj.shift x (-s) ≤ y ∧ y ≤ Obj.shift x s)
    (al : l < a) (ab : a ≤ b) (bu : b < u) :
    Obj.clip a b x = Obj.clip a b y :=
  le_antisymm
    ((hx.clip_down al.le ab (sub_nonneg.mpr bu.le) le_rfl).symm.trans_le
      (clip_mono le_rfl le_rfl (h _ (sub_pos.mpr bu)).1))
    ((clip_mono le_rfl le_rfl (h _ (sub_pos.mpr al)).2).trans_eq
      (hx.clip_up ab bu.le (sub_nonneg.mpr al.le) le_rfl))

lemma PureOn.clip_eq_of_sq (hx : PureOn l u x)
    (h : sq x y = 0) (al : l < a) (ab : a ≤ b) (bu : b < u) :
    Obj.clip a b x = Obj.clip a b y :=
  hx.clip_eq (fun _ hs => ⟨shift_le_of_sq_eq_zero h hs, le_shift_iff.mpr <|
    shift_le_of_sq_eq_zero ((sq_comm ..).trans h) hs⟩) al ab bu

lemma PureOn.deficit (hx : PureOn l u x) (hy : PureOn l u y)
    (h : y ≤ x) (t : I) :
    x.length - (Obj.shift x (-(t * (u-l))) ⊔ y).length =
      A t * (x.length - y.length) := by
  have e := (saturated_iff_chord (sub_nonneg.mpr hx.ordered) h
    (hy.band.span hx.band)).mp (hy.sq_eq hx h) t
  rw [length_sup, e, D_of_le h, map_sub, map_one]
  ring

lemma PureOn.le_of_local (hx : PureOn l u x) {m : Obj B X} (hm : PureOn l u m)
    (h : m ≤ x) (k : m ≤ y)
    (g : ∀ s : ℝ, 0 < s → Obj.shift x (-s) ≤ y)
    (fin : ∃ r : ℝ, x.length - m.length ≤ A r) : x ≤ y := by
  rcases hx.ordered.eq_or_lt with rfl | p
  · exact hx.upper.trans (hm.lower.trans k)
  obtain ⟨r,hr⟩ := fin
  by_contra bad
  obtain ⟨v, vp, high⟩ := D_gain bad
  obtain ⟨s,sp,small⟩ := exists_between
    (show (0:ℝ) < min 1 (v / (|r|+1)) by positivity)
  have gap : s * r < v := (mul_le_mul_of_nonneg_left
    ((le_abs_self r).trans (le_add_of_nonneg_right zero_le_one)) sp.le).trans_lt
    ((lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp small).2)
  apply (algebraMap_strictMono (Ht B.U) gap).not_ge
  have s₀ : 0 ≤ A s := by simpa using (algebraMap_strictMono (Ht B.U) sp).le
  rw [map_mul]
  refine high.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hr s₀))
  let t : I := ⟨s,sp.le, (lt_min_iff.mp small).1.le⟩
  change _ ≤ A t * _
  rw [← hx.deficit hm h t, D_via_inf]
  have st : 0 < t * (u-l) := mul_pos sp (sub_pos.mpr p)
  exact sub_le_sub_left (length_mono (sup_le
    (le_inf (shift_le x (neg_nonpos.mpr st.le)) (g _ st))
    (le_inf h k))) _

variable {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
variable {Z : ι → Type} [∀ i, AddCommGroup (Z i)] [∀ i, Alphabet (Z i)]
variable {e : ∀ i, X i ≃ Y i × Z i}

lemma gradeQ_sup_anchor (he : Tile e)
    (hx : PureOn l u x) (hq : PureOn l u (gradeQ e x))
    (al : l ≤ a) (au : a ≤ u) :
    gradeQ e (x ⊔ c a) = gradeQ e x ⊔ anchor B Y a := by
  have p := sub_nonneg.mpr al
  have q : a-l ≤ u-l := by linarith
  rw [← add_sub_cancel l a, ← hx.shift_inf p q, ← hq.shift_inf p q,
    gradeQ_inf he, gradeQ_anchor B he, gradeQ_shift he]

lemma gradeK_inf_anchor (he : Tile e)
    (hx : PureOn l u x) (hk : PureOn l u (gradeK e x))
    (al : l ≤ a) (au : a ≤ u) :
    gradeK e (x ⊓ c a) = gradeK e x ⊓ anchor B Z a := by
  have p := sub_nonneg.mpr au
  have q : u-a ≤ u-l := by linarith
  rw [← sub_sub_cancel u a, ← hx.shift_sup p q, ← hk.shift_sup p q,
    gradeK_sup he, gradeK_anchor B he, gradeK_shift he]

lemma gradeQ_clip (he : Tile e)
    (hx : PureOn l u x) (hq : PureOn l u (gradeQ e x))
    (al : l ≤ a) (au : a ≤ u) (b : ℝ) :
    gradeQ e (clip a b x) = clip a b (gradeQ e x) := by
  rw [clip, clip, gradeQ_inf he, gradeQ_anchor B he, gradeQ_sup_anchor he hx hq al au]

lemma gradeK_clip (he : Tile e)
    (hx : PureOn l u x) (hk : PureOn l u (gradeK e x))
    (bl : l ≤ b) (bu : b ≤ u) (ab : a ≤ b) :
    gradeK e (clip a b x) = clip a b (gradeK e x) := by
  rw [clip_alt ab, clip_alt ab, gradeK_sup he, gradeK_anchor B he,
    gradeK_inf_anchor he hx hk bl bu]

end OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Obj
