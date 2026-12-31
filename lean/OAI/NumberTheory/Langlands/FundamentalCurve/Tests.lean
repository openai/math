module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Covariant
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Covariance

/-!
# Rules about contact tests and position changes
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open TimeGroup

variable {G : Ground} {A : Arena G} {a b : Pattern G.Z} {x y : G.Z}
  {M N P : Type}

namespace Pattern

theorem pos_shift (a : Pattern G.Z) (u v x y) :
    0 < a.shift u v (x / y) ↔ 0 < a (u * x / (v * y)) := by
  rw [shift_apply, mul_pos_iff_of_pos_left (scale_pos u)]
  simp [div_eq_mul_inv, mul_assoc]

theorem pos_flip (a : Pattern G.Z) (x y) :
    0 < a.flip (x / y) ↔ 0 < a (y / x) := by
  rw [flip_apply, mul_pos_iff_of_pos_left (scale_pos _), inv_div]

end Pattern

namespace Ground

variable [Zero M] {ν : G.Pt → M → EReal} {f : G.Z → G.Z → M}

theorem Tests.shift (hf : G.Tests ν a f) (u v) :
    G.Tests ν (a.shift u v) (fun x y => f (u * x) (v * y)) := by
  intro x y
  exact ⟨fun h => (hf _ _).zero ((a.pos_shift ..).mp h),
    by rw [D_shift]; exact (hf _ _).depth⟩

theorem Tests.flip [G.LambdaRules] (hf : G.Tests ν a f) :
    G.Tests ν a.flip (fun x y => f y x) := by
  intro x y
  exact ⟨fun h => (hf _ _).zero ((a.pos_flip ..).mp h),
    by rw [D_flip]; exact (hf _ _).depth⟩

theorem Soft.shift (hf : G.Soft ν a f) (u v) :
    G.Soft ν (a.shift u v) (fun x y => f (u * x) (v * y)) :=
  let ⟨_, h, t⟩ := hf; ⟨_, h.shift u v, t.shift u v⟩

theorem Soft.flip [G.LambdaRules] (hf : G.Soft ν a f) :
    G.Soft ν a.flip (fun x y => f y x) :=
  let ⟨_, h, t⟩ := hf; ⟨_, h.flip, t.flip⟩

end Ground

namespace Scores

open Ground

variable [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  {s : Scores A M} {t : Scores A N} {u : Scores A P}

theorem Strict.testsAt {m} (hm : s.Strict m) :
    G.TestsAt s.nu 0 x y m :=
  ⟨by simp, fun p => by simpa using hm.ok (A.inc p)⟩

theorem testsAt_zero (s : Scores A M) [s.Laws] (a x y) :
    G.TestsAt s.nu a x y 0 :=
  ⟨fun _ => rfl, by simp [nu, s.depth_zero]⟩

theorem testsAt_add [s.Laws] {m n} (hm : s.rat m) (hn : s.rat n)
    (h : G.TestsAt s.nu a x y m) (k : G.TestsAt s.nu a x y n) :
    G.TestsAt s.nu a x y (m + n) :=
  ⟨fun e => by rw [h.zero e, k.zero e, add_zero],
    fun p => (le_min (h.depth p) (k.depth p)).trans (s.depth_add _ hm hn)⟩

namespace Embeds

variable [s.Laws] [t.Laws] {i : M → N} {r : ℝ} (e : s.Embeds t r i)
include e

theorem testsAt {m} (hm : s.rat m) :
    G.TestsAt t.nu a x y (i m) ↔ G.TestsAt s.nu a x y m :=
  ⟨fun h => ⟨fun p => e.injective ((h.zero p).trans e.zero.symm),
      fun p => (h.depth p).trans_eq (e.depth _ hm)⟩,
   fun h => ⟨fun p => by rw [h.zero p, e.zero],
      fun p => (h.depth p).trans_eq (e.depth _ hm).symm⟩⟩

theorem tests {f} (hf : ∀ x y, s.rat (f x y)) :
    G.Tests t.nu a (fun x y => i (f x y)) ↔ G.Tests s.nu a f :=
  forall_congr' fun x => forall_congr' fun y => e.testsAt (hf x y)

theorem soft {f} (hf : ∀ x y, s.rat (f x y)) :
    G.Soft t.nu a (fun x y => i (f x y)) ↔ G.Soft s.nu a f :=
  exists_congr fun _ => and_congr_right fun _ => e.tests hf

end Embeds

namespace Combo

variable {c : M → N → P} (h : s.Combo t u c)
include h

variable [u.Laws]

omit [AddCommGroup N] in
theorem zero_left [s.Laws] (n) : c 0 n = 0 :=
  u.rank_eq_zero.mp (le_antisymm ((h.rank_left ..).trans_eq s.rank_zero) (u.rank_nonneg _))

variable [s.Laws] [t.Laws]

theorem testsAt {m n} (hm : s.rat m) (hn : t.rat n)
    (l : G.TestsAt s.nu a x y m) (r : G.TestsAt t.nu b x y n) :
    G.TestsAt u.nu (a + b) x y (c m n) where
  zero p := by
    by_cases e : 0 < a (x / y)
    · rw [l.zero e]; exact h.zero_left _
    · have k : 0 < b (x / y) := lt_of_not_ge (fun g => p.not_ge (add_nonpos (not_lt.mp e) g))
      rw [r.zero k]; exact h.swap.zero_left _
  depth p := by
    rw [D_add, EReal.coe_ennreal_add]
    exact (add_le_add (l.depth p) (r.depth p)).trans (h.depth _ hm hn)

theorem testsAt_left {m n} (hm : s.rat m) (hn : t.Strict n)
    (l : G.TestsAt s.nu a x y m) : G.TestsAt u.nu a x y (c m n) := by
  simpa using h.testsAt hm hn.rat l hn.testsAt

omit [AddCommGroup N] [t.Laws] in
/-- Pole payment. The first factor has enough depth to pay the pole of the second
while retaining `b`; require separately vanishing on the pole-charge carrier
(to avoid infinite duration). -/
theorem pay [G.LambdaRules] {m n} (hm : s.rat m)
    (l : G.TestsAt s.nu (a + b) x y m) (k : x / y ∈ a.carrier → m = 0)
    (r : t.Pole a x y n) :
    G.TestsAt u.nu b x y (c m n) := by
  by_cases e : x / y ∈ a.carrier
  · rw [k e, h.zero_left]
    exact u.testsAt_zero ..
  constructor
  · intro p
    rw [l.zero (add_pos_of_nonneg_of_pos (a.nonneg _) p), h.zero_left]
  · intro p
    apply le_trans _ (h.depth _ hm r.rat)
    apply le_trans _ (add_le_add (l.depth p) (r.depth p))
    rw [D_add, EReal.coe_ennreal_add, add_comm (G.D a x y p : EReal), add_assoc]
    apply le_add_of_nonneg_right
    rw [← sub_eq_add_neg, EReal.sub_self]
    · simpa using D_finite a e p
    · simp

end Combo
end Scores
end OAI.NumberTheory.Langlands.FundamentalCurve
