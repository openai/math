module

public import OAI.NumberTheory.Langlands.Prism.Prism
import OAI.NumberTheory.Langlands.BTBasic
import Mathlib.Tactic.Linarith
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Strips and specialization

First properties and existence on bounded scores. P1, calculus:specialize
and generalizations.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Prism

open Set

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {o : X}
  {L : Type*} [CompleteLattice L] [Ranked L] (R : Prism L o)
  {a b c d : ℝ}

theorem strip_le_case (h : b ≤ a) (u : L) : R.strip a b u = shift o a := by
  simp [strip, sub_pos, h.not_gt]

@[simp] theorem strip_self (a : ℝ) (u : L) : R.strip a a u = shift o a :=
  R.strip_le_case le_rfl u

theorem strip_of_pos (h : a < b) (u : L) :
    R.strip a b u = shift (R.rect ⟨_, sub_pos.mpr h⟩ u).val.val a :=
  dite_eq_left _

theorem strip_eq_shift {w : PosReal} (h : b - a = (w : ℝ)) (u : L) :
    R.strip a b u = shift (R.rect w u).val.val a := by
  obtain ⟨w, hw⟩ := w
  change b - a = w at h
  subst w
  exact R.strip_of_pos (sub_pos.mp hw) u

theorem strip_zero (w : PosReal) (u : L) : R.strip 0 w u = (R.rect w u).val.val := by
  rw [R.strip_eq_shift (sub_zero w.val) u, shift_zero]

theorem strip_mono (a b) : Monotone (R.strip a b) := by
  intro u v h
  unfold strip
  split
  · exact shift_mono (BTWin.le_def.mp (R.rect_mono _ h)) le_rfl
  · exact le_rfl

theorem le_strip (a b) (u : L) : shift o a ≤ R.strip a b u := by
  unfold strip
  split
  · exact shift_mono (R.rect _ u).val.lower le_rfl
  · exact le_rfl

theorem strip_le (hab : a ≤ b) (u : L) : R.strip a b u ≤ shift o b := by
  rcases hab.eq_or_lt with rfl|h
  · exact (R.strip_self ..).le
  rw [R.strip_of_pos h]
  simpa only [shift_shift, sub_add_cancel] using
    shift_mono_left a (R.rect ⟨b - a, sub_pos.mpr h⟩ u).val.upper

theorem rk_strip (hab : a ≤ b) (u : L) :
    rk (R.strip a b u) = rk (shift o a) + (b-a) * rk u := by
  rcases hab.eq_or_lt with rfl|h
  · simp
  rw [R.strip_of_pos h, rk_shift, rk_shift]
  have t := BTWin.len_eq (R.rect ⟨_, sub_pos.mpr h⟩ u)
  rw [R.rk_rect] at t
  change (b-a) * rk u = _ at t
  rw [t]
  linarith

@[simp] theorem strip_bot [CutOK L] (a b) : R.strip a b ⊥ = shift o a := by
  rcases le_total b a with h|h
  · exact R.strip_le_case h ⊥
  exact (eq_of_le_of_rk_ge (R.le_strip ..) (by simp [R.rk_strip h])).symm

theorem strip_top (hab : a ≤ b) : R.strip a b ⊤ = shift o b := by
  refine eq_of_le_of_rk_ge (R.strip_le hab _) ?_
  rw [R.rk_strip hab, rk_shift, rk_shift, R.mass]
  linarith

/-- Clipping a strip. -/
theorem strip_subinterval (ac : a ≤ c) (cd : c ≤ d) (db : d ≤ b) (u : L) :
    (R.strip a b u ⊓ shift o d) ⊔ shift o c = R.strip c d u := by
  rcases cd.eq_or_lt with rfl|cd
  · rw [strip_self, sup_eq_right.mpr inf_le_right]
  have ab : a < b := ac.trans_lt (cd.trans_le db)
  let w : PosReal := ⟨_, sub_pos.mpr ab⟩
  let v : PosReal := ⟨_, sub_pos.mpr cd⟩
  have fits : Fits w (c-a) v :=
    ⟨sub_nonneg.mpr ac, by change _ + (d-c) ≤ b-a; linarith⟩
  rw [R.strip_of_pos cd, ← R.layer_rect fits, BTWin.layer, BTWin.val_val_clip,
    shift_sup, shift_inf, shift_shift, shift_shift]
  rw [show -(c-a)+c = a by linarith, show v.val+c = d from sub_add_cancel ..,
    R.strip_of_pos ab]

theorem inf_strip_right (ad : a ≤ d) (db : d ≤ b) (u : L) :
    R.strip a b u ⊓ shift o d = R.strip a d u := by
  rw [← R.strip_subinterval le_rfl ad db,
    sup_eq_left.mpr (le_inf (R.le_strip ..) (shift_mono le_rfl ad))]

/-- Advancing the start (even past the end of the strip). -/
theorem sup_strip_left (ac : a ≤ c) (b) (u : L) :
    R.strip a b u ⊔ shift o c = R.strip c b u := by
  rcases le_total c b with cb|bc
  · rw [← R.strip_subinterval ac cb le_rfl, inf_eq_left.mpr (R.strip_le (ac.trans cb) u)]
  rw [R.strip_le_case bc]
  rw [sup_eq_right]
  rcases le_total b a with ba|ab
  · rw [R.strip_le_case ba]
    exact shift_mono le_rfl ac
  exact (R.strip_le ab u).trans (shift_mono le_rfl bc)

theorem strip_mono_left (ac : a ≤ c) (b) (u : L) :
    R.strip a b u ≤ R.strip c b u :=
  le_sup_left.trans (R.sup_strip_left ac b u).le

theorem strip_mono_right (a) (db : d ≤ b) (u : L) :
    R.strip a d u ≤ R.strip a b u := by
  rcases le_total a d with ad|da
  · rw [← R.inf_strip_right ad db]
    exact inf_le_left
  rw [R.strip_le_case da]
  exact R.le_strip ..

theorem shift_strip (a b s) (u : L) :
    shift (R.strip a b u) s = R.strip (a + s) (b + s) u := by
  rcases lt_or_ge a b with h|h
  · let w : PosReal := ⟨_, sub_pos.mpr h⟩
    rw [R.strip_eq_shift (w := w) rfl,
      R.strip_eq_shift (w := w) (add_sub_add_right_eq_sub _ _ s), shift_shift]
  rw [R.strip_le_case h, shift_shift, R.strip_le_case (by linarith)]


/-! ## Sending a score -/

open MeasureTheory in
private lemma strip_separate {x y : X} (h : ∀ a, x ≤ y ⊔ shift o a) : x ≤ y := by
  have hb (t : ℝ) : gap x y ≤ gap o (shift y t) := by
    refine (gap_mono_left (h (-t)) y).trans ?_
    rw [← neg_neg t, neg_neg (-t), ← gap_shift_left]
    rw [gap_eq, gap_eq, sup_comm y, sup_assoc, sup_idem]
  have hi : IntegrableOn (fun _ : ℝ => gap x y) (Ici 0) :=
    Integrable.mono_nonneg (BT.integrable_gap y o) aestronglyMeasurable_const
      (.of_forall fun _ => gap_nonneg ..) (.of_forall hb)
  simpa [integrableOn_const_iff, Real.volume_Ici] using hi

namespace Sends

variable {R} {F G : Score L} {x y : X}

theorem strip_le (hx : R.Sends F x) (a b) :
    R.strip a b (F.ge b) ≤ x ⊔ shift o a :=
  (hx a).1 (mem_range_self b)

theorem le (hx : R.Sends F x)
    (h : ∀ a b, R.strip a b (F.ge b) ≤ y ⊔ shift o a) :
    x ≤ y := by
  apply strip_separate (o := o)
  intro a
  refine le_sup_left.trans ((hx a).2 ?_)
  rintro _ ⟨b, rfl⟩
  exact h a b

theorem mono (hx : R.Sends F x) (hy : R.Sends G y) (h : F ≤ G) : x ≤ y :=
  hx.le fun a b => (R.strip_mono a b (h b)).trans (hy.strip_le a b)

theorem unique (hx : R.Sends F x) (hy : R.Sends F y) : x = y :=
  le_antisymm (hx.mono hy le_rfl) (hy.mono hx le_rfl)

theorem send_eq (hx : R.Sends F x) : R.send F = x := by
  have : Nonempty X := ⟨o⟩
  have e : ∃ x, R.Sends F x := ⟨_, hx⟩
  exact ((Classical.epsilon_spec e) : R.Sends F (R.send F)).unique hx

theorem addConst (hx : R.Sends F x) (s : ℝ) : R.Sends (F.addConst s) (shift x s) := by
  have ge (b) : (F.addConst s).ge (b+s) = F.ge b :=
    by rw [Score.ge_addConst, add_sub_cancel_right]
  intro a
  obtain ⟨a, rfl⟩ : ∃ c, a = c+s := ⟨a-s, by rw [sub_add_cancel]⟩
  rw [← shift_shift, ← shift_sup]
  constructor
  · rintro _ ⟨b, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ c, b = c+s := ⟨b-s, by rw [sub_add_cancel]⟩
    dsimp only
    rw [ge, ← R.shift_strip, shift_le_shift_iff]
    exact hx.strip_le a b
  · intro y hy
    rw [shift_le_iff]
    apply (hx a).2
    rintro _ ⟨b, rfl⟩
    rw [← shift_le_iff, shift_strip, ← ge]
    exact hy (mem_range_self (b+s))

end Sends


variable {F : Score L} {x : X}

private lemma raw_floor (a : ℝ)
    {z} (hz : z ∈ upperBounds (range fun b => R.strip a b (F.ge b))) :
    shift o a ≤ z :=
  (R.le_strip a a (F.ge a)).trans (hz (mem_range_self a))

private lemma floor_at {c : ℝ} (h : F.ge c = ⊤) (hac : a ≤ c)
    {z} (hz : z ∈ upperBounds (range fun b => R.strip a b (F.ge b))) :
    shift o c ≤ z := by
  rw [← R.strip_top hac, ← h]
  exact hz (mem_range_self c)

/-- For scores bounded below, just one starting depth suffices. -/
theorem sends_lower (h : F.ge a = ⊤)
    (hx : IsLUB (range fun b => R.strip a b (F.ge b)) x) :
    R.Sends F x := by
  intro c
  rcases le_total a c with ac|ca
  · constructor
    · rintro _ ⟨b, rfl⟩
      exact (R.sup_strip_left ac b (F.ge b)).ge.trans
        (sup_le_sup (hx.1 (mem_range_self b)) le_rfl)
    · intro z hz
      refine sup_le (hx.2 ?_) (R.raw_floor c hz)
      rintro _ ⟨b, rfl⟩
      exact (R.strip_mono_left ac b (F.ge b)).trans (hz (mem_range_self b))
  · constructor
    · rintro _ ⟨b, rfl⟩
      exact (R.strip_mono_left ca b (F.ge b)).trans
        ((hx.1 (mem_range_self b)).trans le_sup_left)
    · intro z hz
      refine sup_le (hx.2 ?_) (R.raw_floor c hz)
      rintro _ ⟨b, rfl⟩
      exact (R.sup_strip_left ca b (F.ge b)).ge.trans
        (sup_le (hz (mem_range_self b)) (R.floor_at h ca hz))

variable [CutOK L]

private lemma raw_ceiling (h : F ≤ .constant b) (a) :
    shift o (max a b) ∈ upperBounds (range fun c => R.strip a c (F.ge c)) := by
  rintro _ ⟨c, rfl⟩
  refine (R.strip_mono _ _ (h c)).trans ?_
  rw [Score.ge_constant]
  split_ifs with hc
  · refine (R.strip_mono_right a (hc.trans (le_max_right a b)) ⊤).trans ?_
    exact R.strip_le (le_max_left ..) _
  · rw [R.strip_bot]
    exact shift_mono le_rfl (le_max_left ..)

omit [Ranked L] [CutOK L] in
private lemma bottom_full (h : Score.constant a ≤ F) : F.ge a = ⊤ :=
  top_unique ((show (Score.constant (L := L) a).ge a = ⊤ by simp).ge.trans (h a))

theorem sends_bounded [RankCC X] (h : F.Bounded) : R.Sends F (R.send F) := by
  obtain ⟨a, b, ha, hb⟩ := h
  obtain ⟨x, hx⟩ := Ranked.exists_isLUB _ (range_nonempty _) ⟨_, R.raw_ceiling hb a⟩
  have t := R.sends_lower (bottom_full ha) hx
  rw [t.send_eq]
  exact t

theorem sends_constant (a : ℝ) : R.Sends (.constant a) (shift o a) := by
  refine R.sends_lower (bottom_full (a := a) le_rfl) ⟨?_, fun _ hz => R.raw_floor a hz⟩
  simpa only [max_self] using R.raw_ceiling (b := a) le_rfl a


theorem sends_zero : R.Sends 0 o := by
  change R.Sends (.constant 0) o
  simpa only [shift_zero] using R.sends_constant 0

theorem Sends.bounds {R : Prism L o} (hx : R.Sends F x) (h : F.InRange a b) :
    shift o a ≤ x ∧ x ≤ shift o b :=
  ⟨(R.sends_constant a).mono hx h.1, hx.mono (R.sends_constant b) h.2⟩

private theorem sends_indicator (u : L) {w : ℝ} (hw : 0 < w)
    (hf : ∀ t, F.ge t = if t ≤ 0 then ⊤ else if t ≤ w then u else ⊥) :
    R.Sends F (R.strip 0 w u) := by
  refine R.sends_lower (a := 0) (by simp [hf]) ⟨?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    dsimp only
    rw [hf]
    split_ifs with ht h
    · rw [R.strip_le_case ht]
      exact R.le_strip ..
    · exact R.strip_mono_right 0 h _
    · rw [R.strip_bot]
      exact R.le_strip ..
  · intro z hz
    have f : F.ge w = u := by simp [hf, hw.not_ge]
    exact (congrArg (R.strip 0 w) f).ge.trans (hz (mem_range_self w))

theorem sends_ind (u : L) : R.Sends (.ind u) (R.strip 0 1 u) :=
  R.sends_indicator u zero_lt_one (Score.ge_ind _)

omit [Ranked L] [CutOK L] in
theorem ge_scale_pos (F : Score L) {w : ℝ} (hw : 0 < w) (t : ℝ) :
    (F.scale w).ge t = F.ge (t / w) := F.ge_scale hw t

theorem sends_scale_ind (u : L) {w : ℝ} (hw : 0 < w) :
    R.Sends ((Score.ind u).scale w) (R.strip 0 w u) := by
  refine R.sends_indicator u hw ?_
  intro t
  rw [ge_scale_pos _ hw, Score.ge_ind]
  simp only [div_le_iff₀ hw, zero_mul, one_mul]

omit [CutOK L] in
open Filter Topology in
open scoped RankMetric in
/-- Upper half of the strip sandwich; the lower half follows from
`Sends.strip_le`. Uses directed convergence to allow unbounded scores. -/
theorem Sends.clip_le [RankCC X] {R : Prism L o} (hx : R.Sends F x) (hab : a ≤ b) :
    (x ⊔ shift o a) ⊓ shift o b ≤ R.strip a b (F.gt a) := by
  let := Ranked.metricSpace X
  let f t := R.strip a t (F.gt a) ⊓ (x ⊔ shift o a)
  have lim : Tendsto f atTop (𝓝 (x ⊔ shift o a)) := by
    refine tendsto_atTop_isLUB
      (fun _ _ h => inf_le_inf (R.strip_mono_right a h _) le_rfl) ⟨?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact inf_le_right
    · intro y hy
      apply (hx a).2
      rintro _ ⟨t, rfl⟩
      refine le_trans (b := f t) (le_inf ?_ (hx.strip_le a t)) (hy (mem_range_self t))
      rcases lt_or_ge a t with h|h
      · exact R.strip_mono _ _ (F.ge_le_gt h)
      · simp only [R.strip_le_case h, le_refl]
  refine le_of_tendsto (lim.inf_nhds tendsto_const_nhds) ?_
  filter_upwards [eventually_ge_atTop b] with t ht
  exact (inf_le_inf inf_le_left le_rfl).trans (R.inf_strip_right hab ht _).le

end OAI.NumberTheory.Langlands.Prism

/-!
## Strip crossing criterion

Comparison of specialized points is equivalent to comparison of
the corresponding strips at every width, with the low score threshold
used on one side and the high one on the other.
-/


namespace OAI.NumberTheory.Langlands

open Filter Topology

/-- Sufficient criterion for monotonicity: explain any drop by
width times a potential drop (no regularity required). -/
theorem le_of_costed_drop (f c : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ ⦃s t⦄, a ≤ s → s < t → t ≤ b → f s - f t ≤ (t-s) * (c s - c t)) :
    f a ≤ f b := by
  have step (n : ℕ) {s t} (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) :
      2 ^ n * (f s - f t) ≤ (t-s) * (c s - c t) := by
    induction n generalizing s t with
    | zero => simpa using h hs hst ht
    | succ n ih =>
      have hs' : s < (s+t)/2 := by linarith
      have ht' : (s+t)/2 < t := by linarith
      rw [pow_succ]
      linarith only [ih hs hs' (ht'.le.trans ht), ih (hs.trans hs'.le) ht' ht]
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  by_contra! k
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    (((b-a) * (c a - c b)) / (f a - f b)) one_lt_two
  exact ((div_lt_iff₀ (by linarith)).mp hn).not_ge (step n le_rfl hab le_rfl)


namespace Prism.Sends

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [RankCC X] {o : X}
  {L : Type*} [CompleteLattice L] [Ranked L] {R : Prism L o}
  {F G : Score L} {x y : X} {a b : ℝ}

theorem covers (hy : R.Sends G y) (hab : a ≤ b)
    (xb : x ≤ shift o b)
    (h : ∀ s, a ≤ s → s < b → x ≤ R.strip s b (G.gt s)) :
    x ≤ y ⊔ shift o a := by
  let f s := (y ⊔ shift o s) ⊓ shift o b
  have t : gap x (f b) ≤ 0 := gap_nonpos.mpr (le_inf (xb.trans le_sup_right) xb)
  refine le_trans (b := f a) (gap_nonpos.mp (le_trans ?_ t)) inf_le_left
  refine le_of_costed_drop (fun s => gap x (f s)) (fun s => rk (G.ge s)) hab ?_
  intro s u hs hu hb
  have sb := hu.trans_le hb
  let w := R.strip s b (G.ge s)
  have hi := R.strip_mono s b (G.gt_le_ge s)
  have xw : x ≤ w := (h s hs sb).trans hi
  have fw : f s ≤ w := (hy.clip_le sb.le).trans hi
  have low : R.strip s u (G.ge u) ≤ f s :=
    le_inf (hy.strip_le s u) ((R.strip_le hu.le _).trans (shift_mono le_rfl hb))
  have rise : f u = f s ⊔ shift o u := by
    dsimp only [f]
    rw [inf_comm, inf_comm _ (shift o b),
      inf_sup_assoc_of_le _ (shift_mono le_rfl hb), sup_assoc,
      sup_eq_right.mpr (shift_mono le_rfl hu.le)]

  calc
    _ = gap x (f s) - gap x (w ⊓ f u) := by
      rw [gap, gap, gap, ← inf_assoc x w, inf_eq_left.mpr xw]
    _ ≤ gap (w ⊓ f u) (f s) := sub_le_iff_le_add'.mpr (gap_triangle ..)
    _ = gap (R.strip s u (G.ge s)) (f s) := by
      rw [rise, sup_comm, ← inf_sup_assoc_of_le _ fw]
      dsimp only [w]
      rw [R.inf_strip_right hu.le hb, gap_eq, gap_eq, sup_assoc, sup_idem]
    _ ≤ gap (R.strip s u (G.ge s)) (R.strip s u (G.ge u)) := gap_anti_right low _
    _ = _ := by
      rw [gap, inf_eq_right.mpr (R.strip_mono s u ((G.ge_le_gt hu).trans (G.gt_le_ge s))),
        R.rk_strip hu.le, R.rk_strip hu.le]
      ring


variable {L' : Type*} [CompleteLattice L'] [Ranked L']
  {Q : Prism L' o} {F' : Score L'}

theorem le_of_cross (hx : Q.Sends F' x) (hy : R.Sends G y)
    (h : ∀ s t, s < t → Q.strip s t (F'.ge t) ≤ R.strip s t (G.gt s)) :
    x ≤ y := by
  refine hx.le fun a b => ?_
  rcases le_total b a with hb|hb
  · rw [Q.strip_le_case hb]
    exact le_sup_right
  · exact hy.covers hb (Q.strip_le hb _)
      (fun s hs hb => (Q.strip_mono_left hs b _).trans (h s b hb))

theorem le_iff_cross (hx : Q.Sends F' x) (hy : R.Sends G y) :
    x ≤ y ↔ ∀ s t, s < t → Q.strip s t (F'.ge t) ≤ R.strip s t (G.gt s) := by
  refine ⟨fun h s t hs => le_trans ?_ (hy.clip_le hs.le), hx.le_of_cross hy⟩
  exact le_inf ((hx.strip_le ..).trans (sup_le_sup_right h _)) (Q.strip_le hs.le _)

end OAI.NumberTheory.Langlands.Prism.Sends
