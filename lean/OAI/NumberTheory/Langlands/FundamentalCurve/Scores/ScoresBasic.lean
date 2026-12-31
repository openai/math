module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Laws

/-! # Elementary consequences of the score laws -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Scores

open TimeGroup

section
variable {G : Ground} {A : Arena G} {M : Type} [AddCommGroup M]
variable (s : Scores A M) [s.Laws]

@[simp] theorem rank_zero : s.rank 0 = 0 := s.rank_eq_zero.mpr rfl

theorem rank_pos {x} : 0 < s.rank x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (s.rank_nonneg x), ne_comm, Ne, s.rank_eq_zero]

/-- Rank metric. -/
@[implicit_reducible] def rankMetric : MetricSpace M where
  dist x y := s.rank (x-y)
  dist_self x := by rw [sub_self, s.rank_zero]
  dist_comm x y := by rw [← s.rank_neg, neg_sub]
  dist_triangle x y z := by simpa using s.rank_add (x-y) (y-z)
  eq_of_dist_eq_zero h := sub_eq_zero.mp (s.rank_eq_zero.mp h)

theorem rat_zero : s.rat 0 := s.clear_zero.rat
theorem strict_zero : s.Strict 0 := s.clear_strict s.clear_zero
theorem strictAt_zero (p) : s.StrictAt p 0 := s.strict_zero.strictAt p

@[simp] theorem height_zero : s.height 0 = 0 := s.clear_zero.ht

@[simp] theorem tan_zero (p) : s.tan p 0 = 0 := s.tan_clear p s.clear_zero
@[simp] theorem tr_zero (z) : s.tr z 0 = 0 := s.tr_clear z s.clear_zero

variable {s} {p : A.Pt} {x y : M}

theorem Clear.strict (h : s.Clear x) : s.Strict x := s.clear_strict h
theorem Clear.strictAt (h : s.Clear x) (p) : s.StrictAt p x := h.strict.strictAt p

theorem Clear.neg (h : s.Clear x) : s.Clear (-x) :=
  ⟨s.rat_neg h.rat, (s.height_neg h.rat).trans h.ht⟩

theorem Clear.add (h : s.Clear x) (g : s.Clear y) : s.Clear (x+y) := by
  have r := s.rat_add h.rat g.rat
  refine ⟨r, le_antisymm ?_ (s.height_nonneg r)⟩
  simpa only [h.ht, g.ht, add_zero] using s.height_add h.rat g.rat

theorem StrictAt.neg (h : s.StrictAt p x) : s.StrictAt p (-x) :=
  ⟨s.rat_neg h.rat, by rw [s.depth_neg _ h.rat]; exact h.ok⟩

theorem StrictAt.add (h : s.StrictAt p x) (g : s.StrictAt p y) : s.StrictAt p (x+y) :=
  ⟨s.rat_add h.rat g.rat, (le_min h.ok g.ok).trans (s.depth_add _ h.rat g.rat)⟩

theorem Strict.neg (h : s.Strict x) : s.Strict (-x) :=
  ⟨s.rat_neg h.rat, fun p => (h.strictAt p).neg.ok⟩

theorem Strict.add (h : s.Strict x) (g : s.Strict y) : s.Strict (x+y) :=
  ⟨s.rat_add h.rat g.rat, fun p => ((h.strictAt p).add (g.strictAt p)).ok⟩

theorem Clear.sub (h : s.Clear x) (g : s.Clear y) : s.Clear (x-y) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

theorem StrictAt.sub (h : s.StrictAt p x) (g : s.StrictAt p y) : s.StrictAt p (x-y) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

theorem Strict.sub (h : s.Strict x) (g : s.Strict y) : s.Strict (x-y) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

theorem StrictAt.tr {z : G.Z} (h : s.StrictAt (z • p) x) : s.StrictAt p (s.tr z x) := by
  refine ⟨s.rat_tr z h.rat, ?_⟩
  rw [s.depth_tr _ _ h.rat]
  exact EReal.mul_nonneg (by exact_mod_cast (scale_pos z).le) h.ok

theorem Strict.tr (h : s.Strict x) (z : G.Z) : s.Strict (s.tr z x) :=
  ⟨s.rat_tr z h.rat, fun _ => (h.strictAt _).tr.ok⟩

variable (s)

theorem tan_neg (h : s.StrictAt p x) : s.tan p (-x) = -s.tan p x := by
  rw [eq_neg_iff_add_eq_zero, ← s.tan_add h.neg h, neg_add_cancel, s.tan_zero]

theorem tr_neg (z) (h : s.rat x) : s.tr z (-x) = -s.tr z x := by
  rw [eq_neg_iff_add_eq_zero, ← s.tr_add z (s.rat_neg h) h, neg_add_cancel, s.tr_zero]

theorem tan_sub (h : s.StrictAt p x) (g : s.StrictAt p y) :
    s.tan p (x-y) = s.tan p x - s.tan p y := by
  rw [sub_eq_add_neg, s.tan_add h g.neg, s.tan_neg g, sub_eq_add_neg]

theorem tr_sub (z) (h : s.rat x) (g : s.rat y) :
    s.tr z (x-y) = s.tr z x - s.tr z y := by
  rw [sub_eq_add_neg, s.tr_add z h (s.rat_neg g), s.tr_neg z g, sub_eq_add_neg]

theorem rat_sub (h : s.rat x) (g : s.rat y) : s.rat (x-y) := by
  rw [sub_eq_add_neg]; exact s.rat_add h (s.rat_neg g)

theorem q_clear (p d) (h : s.Clear x) : s.q p d x = s.rank x := by
  have g := h.strictAt p
  refine le_antisymm (s.q_le d g) ?_
  have e : s.rank x = s.q p 0 x := by simpa [s.tan_clear _ h] using s.rank_tan g
  rw [e]
  rcases le_total 0 d with hd | hd
  · exact s.q_mono g hd
  · exact (s.q_of_nonpos g hd).symm.le

@[simp] theorem q_zero (p d) : s.q p d 0 = 0 := (s.q_clear p d s.clear_zero).trans s.rank_zero

theorem rank_tan_le (h : s.StrictAt p x) : s.rank (s.tan p x) ≤ s.rank x := by
  rw [s.rank_tan h]; exact s.q_le _ h

theorem tan_eq_zero (h : s.rat x) (hd : 0 < s.depth p x) : s.tan p x = 0 := by
  have g : s.StrictAt p x := ⟨h, hd.le⟩
  obtain ⟨d, hd₀, hd'⟩ := EReal.exists_between_coe_real hd
  have hd₀ : 0 < d := by exact_mod_cast hd₀
  rw [← s.rank_eq_zero, s.rank_tan g]
  refine le_antisymm ((s.q_mono g hd₀.le).trans ?_) (s.q_nonneg 0 g)
  exact ((s.q_zero_iff g hd₀).mpr hd'.le).le

theorem depth_eq_zero (h : s.StrictAt p x) (ht : s.tan p x ≠ 0) : s.depth p x = 0 :=
  le_antisymm (le_of_not_gt (fun hd => ht (s.tan_eq_zero h.rat hd))) h.ok

theorem depth_clear (p) (h : s.Clear x) (hn : x ≠ 0) : s.depth p x = 0 :=
  s.depth_eq_zero (h.strictAt p) ((s.tan_clear p h).trans_ne hn)

end

variable {G : Ground} {A : Arena G} {M N L : Type}
variable {s : Scores A M} {t : Scores A N} {u : Scores A L}

namespace Combo

variable {c : M → N → L} (h : s.Combo t u c)
include h

theorem strictAt {p f g} (hf : s.StrictAt p f) (hg : t.StrictAt p g) :
    u.StrictAt p (c f g) :=
  ⟨h.rat hf.rat hg.rat, (add_nonneg hf.ok hg.ok).trans (h.depth p hf.rat hg.rat)⟩

theorem strict {f g} (hf : s.Strict f) (hg : t.Strict g) : u.Strict (c f g) :=
  ⟨h.rat hf.rat hg.rat, fun p => (h.strictAt (hf.strictAt p) (hg.strictAt p)).ok⟩

theorem clear [AddCommGroup L] [u.Laws] {f g} (hf : s.Clear f) (hg : t.Clear g) :
    u.Clear (c f g) := by
  have r := h.rat hf.rat hg.rat
  refine ⟨r, le_antisymm ?_ (u.height_nonneg r)⟩
  simpa only [hf.ht, hg.ht, add_zero] using h.height hf.rat hg.rat

end Combo

namespace Inverse

theorem clear {f g} (e : s.Inverse t f g) (h : s.Clear f) : t.Clear g :=
  ⟨e.rat h.rat, (e.height h.rat).trans h.ht⟩

end Inverse

namespace Pres

variable {r : ℝ} {i : M → N} (e : s.Pres t r i)
include e

theorem rat {x} (h : s.rat x) : t.rat (i x) := e.rat_iff.mpr h

theorem strictAt {p x} (h : s.StrictAt p x) : t.StrictAt p (i x) :=
  ⟨e.rat h.rat, by rw [e.depth p h.rat]; exact h.ok⟩

theorem strict {x} (h : s.Strict x) : t.Strict (i x) :=
  ⟨e.rat h.rat, fun p => (e.strictAt (h.strictAt p)).ok⟩

theorem strictAt_iff {p x} : t.StrictAt p (i x) ↔ s.StrictAt p x := by
  refine ⟨fun h => ?_, e.strictAt⟩
  have r := e.rat_iff.mp h.rat
  exact ⟨r, by rw [← e.depth p r]; exact h.ok⟩

theorem strict_iff {x} : t.Strict (i x) ↔ s.Strict x :=
  ⟨fun h => ⟨e.rat_iff.mp h.rat, fun p => (e.strictAt_iff.mp (h.strictAt p)).ok⟩, e.strict⟩

theorem clear {x} (h : s.Clear x) : t.Clear (i x) :=
  ⟨e.rat h.rat, by rw [e.height h.rat, h.ht, zero_mul]⟩

theorem clear_iff {x} : t.Clear (i x) ↔ s.Clear x := by
  refine ⟨fun h => ?_, e.clear⟩
  have g := e.rat_iff.mp h.rat
  exact ⟨g, (mul_eq_zero.mp ((e.height g).symm.trans h.ht)).resolve_right e.pos.ne'⟩
