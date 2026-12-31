module

public import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Bounds for scalar operations; clipping
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Score

variable {L : Type*} [CompleteLattice L] {F G : Score L} {a b c d : ℝ}

theorem inRange_ind (x : L) : (ind x).InRange 0 1 := by
  rw [InRange, ← ge_eq_top, ← gt_eq_bot]
  simp

theorem InRange.bounded (h : F.InRange a b) : F.Bounded := ⟨_,_,h⟩

theorem InRange.mono (h : F.InRange a b) (ha : c ≤ a) (hb : b ≤ d) :
    F.InRange c d :=
  ⟨(constant_mono ha).trans h.1, h.2.trans (constant_mono hb)⟩

theorem InRange.ge_eq_top (h : F.InRange a b) {s : ℝ} (hs : s ≤ a) : F.ge s = ⊤ :=
  (F.ge_eq_top s).mpr ((constant_mono hs).trans h.1)

theorem InRange.ge_eq_bot (h : F.InRange a b) {s : ℝ} (hs : b < s) : F.ge s = ⊥ :=
  bot_unique ((F.ge_le_gt hs).trans ((F.gt_eq_bot b).mpr h.2).le)

theorem InRange.map (h : F.InRange a b) (f : ℝ → ℝ) (hf : Monotone f) :
    (F.map f hf).InRange (f a) (f b) := by
  constructor
  · refine le_iff_gt.mpr fun t => ?_
    rw [gt_constant, gt_map]
    split
    · exact le_iSup₂_of_le a (by assumption) (h.ge_eq_top le_rfl).ge
    · exact bot_le
  · rw [← gt_eq_bot, gt_map]
    exact bot_unique (iSup₂_le fun _ hs => (h.ge_eq_bot (lt_of_not_ge fun g =>
      hs.not_ge (hf g))).le)

theorem InRange.addConst (h : F.InRange a b) (t : ℝ) :
    (F.addConst t).InRange (a + t) (b + t) := h.map ..

theorem InRange.scale' (h : F.InRange a b) (t : ℝ) :
    (F.scale t).InRange (max t 0 * a) (max t 0 * b) := h.map ..

theorem InRange.scale (h : F.InRange a b) {t : ℝ} (ht : 0 ≤ t) :
    (F.scale t).InRange (t * a) (t * b) := by
  simpa only [max_eq_left ht] using h.scale' t

theorem Bounded.map (h : F.Bounded) (f : ℝ → ℝ) (hf : Monotone f) : (F.map f hf).Bounded := by
  obtain ⟨_,_,h⟩ := h
  exact (h.map f hf).bounded

theorem Bounded.scale (h : F.Bounded) (t : ℝ) : (F.scale t).Bounded := h.map ..

theorem Bounded.addConst (h : F.Bounded) (t : ℝ) : (F.addConst t).Bounded := h.map ..

theorem Bounded.exists_inRange (h : F.Bounded) : ∃ t, 0 ≤ t ∧ F.InRange (-t) t := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨_, le_max_left 0 _, h.mono (neg_le.mp (le_max_of_le_right (le_max_left (-a) b)))
    (le_max_of_le_right (le_max_right _ _))⟩

variable [Ranked L] [CutOK L]

theorem InRange.l2 (h : F.InRange a b) : F.L2 := h.bounded.l2

theorem InRange.sup (h : F.InRange a b) (g : G.InRange a b) : (F ⊔ G).InRange a b :=
  ⟨le_sup_of_le_left h.1, sup_le h.2 g.2⟩

theorem InRange.inf (h : F.InRange a b) (g : G.InRange a b) : (F ⊓ G).InRange a b :=
  ⟨le_inf h.1 g.1, inf_le_of_left_le h.2⟩

theorem InRange.map2 (h : F.InRange a b) (g : G.InRange c d) (f : ℝ × ℝ → ℝ) (hf : Monotone f) :
    (F.map2 G f hf).InRange (f (a,c)) (f (b,d)) := by
  constructor
  · refine le_iff_gt.mpr fun t => ?_
    rw [gt_constant, gt_map2]
    split
    · exact le_iSup₂_of_le (a,c) (by assumption)
        (le_inf (h.ge_eq_top le_rfl).ge (g.ge_eq_top le_rfl).ge)
    · exact bot_le
  · rw [← gt_eq_bot, gt_map2]
    refine bot_unique (iSup₂_le fun p hp => ?_)
    rcases lt_or_ge b p.1 with hb|hb
    · exact inf_le_of_left_le (h.ge_eq_bot hb).le
    · exact inf_le_of_right_le (g.ge_eq_bot (lt_of_not_ge fun hd => hp.not_ge (hf ⟨hb,hd⟩))).le

theorem InRange.add (h : F.InRange a b) (g : G.InRange c d) :
    (F + G).InRange (a + c) (b + d) := h.map2 g ..

theorem Bounded.map2 (h : F.Bounded) (g : G.Bounded) (f : ℝ × ℝ → ℝ) (hf : Monotone f) :
    (F.map2 G f hf).Bounded := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,_,g⟩ := g
  exact (h.map2 g f hf).bounded

theorem Bounded.add (h : F.Bounded) (g : G.Bounded) : (F + G).Bounded := h.map2 g ..

theorem Bounded.sup (h : F.Bounded) (g : G.Bounded) : (F ⊔ G).Bounded := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨c,d,g⟩ := g
  exact ((h.mono (min_le_left a c) (le_max_left b d)).sup
    (g.mono (min_le_right a c) (le_max_right b d))).bounded

theorem Bounded.inf (h : F.Bounded) (g : G.Bounded) : (F ⊓ G).Bounded := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨c,d,g⟩ := g
  exact ((h.mono (min_le_left a c) (le_max_left b d)).inf
    (g.mono (min_le_right a c) (le_max_right b d))).bounded

/-- Clip to `[a,b]` (or the constant `a` if `b < a`). -/
def clip (F : Score L) (a b : ℝ) := (F ⊓ constant b) ⊔ constant a

theorem InRange.clip_eq (h : F.InRange a b) : F.clip a b = F := by
  rw [clip, inf_eq_left.mpr h.2, sup_eq_left.mpr h.1]

theorem clip_mono (a b : ℝ) : Monotone (fun F : Score L => F.clip a b) :=
  fun _ _ h => sup_le_sup (inf_le_inf h le_rfl) le_rfl

variable (F)

theorem inRange_clip (h : a ≤ b) : (F.clip a b).InRange a b :=
  ⟨le_sup_right, sup_le inf_le_right (constant_mono h)⟩

@[simp] theorem bounded_clip (a b : ℝ) : (F.clip a b).Bounded :=
  ⟨a,max a b,le_sup_right,sup_le (inf_le_right.trans (constant_mono (le_max_right ..)))
    (constant_mono (le_max_left ..))⟩

theorem ge_clip (a b t : ℝ) :
    (F.clip a b).ge t = if t ≤ a then ⊤ else if t ≤ b then F.ge t else ⊥ := by
  rw [clip, ge_sup, ge_inf, ge_constant, ge_constant]
  split_ifs <;> simp

theorem gt_clip (a b t : ℝ) :
    (F.clip a b).gt t = if t < a then ⊤ else if t < b then F.gt t else ⊥ := by
  rw [clip, gt_sup, gt_inf, gt_constant, gt_constant]
  split_ifs <;> simp

theorem clip_eq_swap (h : a ≤ b) : F.clip a b = (F ⊔ constant a) ⊓ constant b := by
  refine Score.ext (funext fun t => ?_)
  rw [ge_clip, ge_inf, ge_sup, ge_constant, ge_constant]
  split_ifs with ha hb
  · simp
  · exact False.elim (hb (ha.trans h))
  all_goals simp

theorem clip_clip (ha : a ≤ c) (hb : d ≤ b) :
    (F.clip a b).clip c d = F.clip c d := by
  refine Score.ext (funext fun t => ?_)
  simp only [ge_clip]
  by_cases h : t ≤ c
  · rw [ite_eq_left h, ite_eq_left h]
  have ha' : ¬t ≤ a := fun g => h (g.trans ha)
  by_cases g : t ≤ d
  · simp only [h, g, ha', g.trans hb, ite_true, ite_false]
  simp only [h, g, ite_false]

end OAI.NumberTheory.Langlands.Score
