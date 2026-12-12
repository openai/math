module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.PhaseDistance
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Coordinates

/-! # Fractional splitting on a band
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

variable {ι : Type} {B : DigitBand ι}

/-- Coarse label. -/
def coarse (x : Labels B) (i : ι) : ℤ := ⌊x.xy i⌋

lemma part_nonneg (x : Labels B) (i : ι) : 0 ≤ (part i x).re :=
  Int.fract_nonneg _

lemma norm_part (i : ι) (x : Labels B) : ‖part i x‖ ≤ 1 := by
  rw [part, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

def Straddles (B : DigitBand ι) (d : ℕ := 0) : Prop :=
  (Region.dark d).all ι ≤ B

namespace Straddles
omit [Digit] in
lemma apply {d} (h : Straddles B d) (i : ι) : (B i).lo ≤ - (d:ℤ) ∧ 0 ≤ (B i).hi :=
  ⟨(h i).1, (h i).2⟩

omit [Digit] in
lemma zero {d} (h : Straddles B d) : Straddles B := fun i =>
  ⟨(h.apply i).1.trans (by simp [Region.dark]), (h.apply i).2⟩

omit [Digit] in
lemma radial' {n d : ℕ} (h : d ≤ n) : Straddles (radial n : DigitBand ι) d :=
  fun i => ⟨by simp [Region.dark, h], by simp [Region.dark]⟩

omit [Digit] in
lemma low_hi (h : Straddles B) (i) : (B.low 0 i).hi = 0 := by
  have := h.apply i
  simp [DigitBand.low]; omega

lemma small (h : Straddles B) (x : Labels (B.low 0)) (i) : x.xy i < 1 := by
  simpa only [h.low_hi, tick_zero, Labels.xy] using Word.xy_lt (x i)

lemma large (h : Straddles B) (x : Labels (B.high 0)) (i) : x.xy i = (x i).val := by
  have e : (B.high 0 i).lo = 0 := by
    have := h.apply i
    simp [DigitBand.high]; omega
  rw [Labels.xy, Word.xy, e, tick_zero, one_mul]

lemma coarse_val (h : Straddles B) (x : Labels B) (i) :
    coarse x i = (((B.cut 0).split x).2 i).val := by
  rw [coarse, ← (B.cut 0).split_xy x, Pi.add_apply, h.large,
    Int.floor_add_natCast,
    Int.floor_eq_zero_iff.mpr
      ⟨(show 0 ≤ ((B.cut 0).split x).1.xy i from Word.xy_nonneg _), h.small ..⟩, zero_add]

lemma part_val (h : Straddles B) (x : Labels B) (i) :
    part i x = ((B.cut 0).split x).1.xy i := by
  rw [part, ← (B.cut 0).split_xy x, Pi.add_apply, h.large,
    Int.fract_add_natCast,
    Int.fract_eq_self.mpr
      ⟨(show 0 ≤ ((B.cut 0).split x).1.xy i from Word.xy_nonneg _), h.small ..⟩]

section step
variable [Finite ι] (h : Straddles B) (A : Arena) (t : Therm)
include h

/-- Express step as reading the coarse label. -/
lemma step :
    B.step A t 0 = reread A t.l t.u (@coarse _ ι B) := by
  have hl := t.le
  rw [DigitBand.step, DigitBand.steps]
  change run (B.cut 0).split.symm (A.anchor _ t.l ⊠ A.anchor _ t.u) = _
  rw [← reread_const hl (), ← reread_id hl, reread_pack hl, run_reread hl]
  rw [Equiv.symm_symm]
  apply reread_congr hl
  · intro x y e
    have : ((B.cut 0).split x).2 = ((B.cut 0).split y).2 := by
      have := congrArg Prod.snd e; exact this
    funext i
    rw [h.coarse_val, h.coarse_val, this]
  · intro x y e
    refine Prod.ext rfl ?_
    change ((B.cut 0).split x).2 = _
    funext i
    apply ZMod.val_injective
    exact_mod_cast (h.coarse_val x i).symm.trans ((congrFun e i).trans (h.coarse_val y i))

end step
end Straddles
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
