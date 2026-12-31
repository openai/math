module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.ScoresBasic

/-! # Score preserving maps -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Scores

variable {G : Ground} {A : Arena G} {M N L : Type}
variable {s : Scores A M} {t : Scores A N} {u : Scores A L}

theorem Combo.swap {c} (h : s.Combo t u c) : t.Combo s u (fun g f => c f g) where
  rat hf hg := h.rat hg hf
  rank_left f g := h.rank_right g f
  rank_right f g := h.rank_left g f
  height hf hg := (h.height hg hf).trans_eq (add_comm ..)
  depth p _ _ hf hg := (add_comm ..).trans_le (h.depth p hg hf)
  tr z _ _ hf hg := h.tr z hg hf
  tan hf hg := h.tan hg hf
  q_left d _ _ hf hg := h.q_right d hg hf
  q_right d _ _ hf hg := h.q_left d hg hf

theorem Pres.refl (s : Scores A M) : s.Pres s 1 (fun x => x) where
  pos := one_pos
  rank _ := (mul_one _).symm
  rat_iff := .rfl
  height _ := (mul_one _).symm
  depth _ _ _ := rfl
  tr _ _ _ := rfl
  tan _ := rfl
  q _ _ _ := (mul_one _).symm

theorem Pres.trans {a b i j} (e : s.Pres t a i) (g : t.Pres u b j) :
    s.Pres u (a*b) (fun x => j (i x)) where
  pos := mul_pos e.pos g.pos
  rank _ := by rw [g.rank, e.rank, mul_assoc]
  rat_iff := g.rat_iff.trans e.rat_iff
  height h := by rw [g.height (e.rat h), e.height h, mul_assoc]
  depth p _ h := by rw [g.depth p (e.rat h), e.depth p h]
  tr z _ h := by rw [g.tr z (e.rat h), e.tr z h]
  tan h := by rw [g.tan (e.strictAt h), e.tan h]
  q d _ h := by rw [g.q d (e.strictAt h), e.q d h, mul_assoc]

theorem Pres.adjust {a b i j} (e : s.Pres t a i) (hr : a = b) (h : ∀ x, i x = j x) :
    s.Pres t b j := funext h ▸ hr ▸ e

theorem Combo.depth_left {c} (h : s.Combo t u c) {p f g}
    (hf : s.rat f) (hg : t.StrictAt p g) : s.depth p f ≤ u.depth p (c f g) :=
  (le_add_of_nonneg_right hg.ok).trans (h.depth _ hf hg.rat)

theorem Combo.height_left {c} (h : s.Combo t u c) {f g}
    (hf : s.rat f) (hg : t.Clear g) : u.height (c f g) ≤ s.height f := by
  simpa only [hg.ht, add_zero] using h.height hf hg.rat

/-- Composition with a clear split injection preserves scores. -/
theorem Combo.pres [AddCommGroup N] [t.Laws] {P : Type} [AddCommGroup P]
    {v : Scores A P} [v.Laws] {c d i r} (h : s.Combo t u c) (k : u.Combo v s d)
    (hi : t.Clear i) (hr : v.Clear r) (law : ∀ f, d (c f i) r = f) :
    s.Pres u 1 (fun f => c f i) where
  pos := one_pos
  rank f := by
    rw [mul_one]
    refine le_antisymm (h.rank_left ..) ?_
    simpa only [law] using k.rank_left (c f i) r
  rat_iff := ⟨fun hf => by simpa only [law] using k.rat hf hr.rat,
    fun hf => h.rat hf hi.rat⟩
  height hf := by
    rw [mul_one]
    refine le_antisymm (h.height_left hf hi) ?_
    simpa only [law] using k.height_left (h.rat hf hi.rat) hr
  depth p _ hf := by
    refine le_antisymm ?_ (h.depth_left hf (hi.strictAt p))
    simpa only [law] using k.depth_left (h.rat hf hi.rat) (hr.strictAt p)
  tr z _ hf := by rw [h.tr z hf hi.rat, t.tr_clear z hi]
  tan hf := by rw [h.tan hf (hi.strictAt _), t.tan_clear _ hi]
  q a _ hf := by
    rw [mul_one]
    refine le_antisymm (h.q_left a hf (hi.strictAt _)) ?_
    simpa only [law] using k.q_left a (h.strictAt hf (hi.strictAt _)) (hr.strictAt _)
