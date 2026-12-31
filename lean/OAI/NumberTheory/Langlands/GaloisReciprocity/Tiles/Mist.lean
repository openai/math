module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Ghost

/-!
# Looking at ink up to infinitesimal errors

Occasionally we only need to compare pairings to standard,
not ink, precision. The same trim map at scale one is convenient.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Logic.Langlands.Pulse UFrame

variable [Scope] {a b : HR}

/-- Forget infinitesimals. -/
abbrev mist : HR →+ HR := trim 1

lemma mist_eq : mist a = mist b ↔ Infinitesimal (a-b) :=
  trim_eq.trans limited_one.negligible_iff

lemma mist_zero : mist a = 0 ↔ Infinitesimal a :=
  trim_eq_zero.trans limited_one.negligible_iff

lemma mist_std (c : ℝ) : mist (uf.std c) = uf.std c :=
  trim_std ..

lemma mist_mono : Monotone mist := trim_mono 1

lemma mist_lt (h : mist a < mist b) : a < b := mist_mono.reflect_lt h

lemma limited_mist : Limited (mist a) ↔ Limited a := by
  rw [← limited_one.moderate_iff, moderate_trim, limited_one.moderate_iff]

lemma mist_mul (ha : Limited a) (hb : Limited b) :
    mist (a*b) = mist a * mist b :=
  trim_mul ha.moderate hb.moderate

variable [Clock]

lemma mist_ink (x : ∀ [Tick], ℝ) : mist (ink x) = mist (glim x) :=
  (mist_eq.mpr (ink_gap x).infinitesimal).symm

lemma limited_ink (x : ∀ [Tick], ℝ) : Limited (ink x) ↔ Limited (glim x) := by
  rw [← limited_mist, mist_ink, limited_mist]

lemma infinitesimal_ink (x : ∀ [Tick], ℝ) : Infinitesimal (ink x) ↔ Infinitesimal (glim x) := by
  rw [← mist_zero, mist_ink, mist_zero]

variable {X : ∀ [Tick], Type*} [∀ [Tick], MetricSpace X] [∀ [Tick], Zero X]
variable {x y z : ∀ [Tick], X}

lemma limited_gap_of_power (h : Limited (dot z z)) : Limited (gap z 0) :=
  let hz := tame_dot.mpr h.moderate
  (h.add limited_one).of_le (gap_nonneg ..) (by nlinarith [hz.power])

variable [∀ [Tick], CAT0Cone X]

lemma mist_dot (h : Infinitesimal (gap x y)) (hz : Limited (dot z z)) :
    mist (dot x z) = mist (dot y z) := by
  have lz := limited_gap_of_power hz
  refine mist_eq.mpr ((h.mul_limited lz).mono (leO_of_abs_le ?_))
  exact (dot_lip h.limited.moderate lz.moderate).trans (le_abs_self _)

lemma dot_cauchy (hx : Tame x) (hy : Tame y) :
    dot x y ^ 2 ≤ dot x x * dot y y := by
  rw [← hx.power, ← hy.power, ← mul_pow,sq_le_sq]
  exact (dot_abs hx hy).trans (le_abs_self _)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
