module

public import OAI.NumberTheory.Langlands.Fair
public import OAI.NumberTheory.Langlands.FundamentalCurve.PennantRates
import OAI.NumberTheory.Langlands.ED.IsScore.ScoreOps
import OAI.NumberTheory.Langlands.ED.ScoreEuler

/-! # Rank, degree and Gram formulas for a parade -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections ED

variable [Division]
variable {d : Type} [Fintype d]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {F : Parade P L G d}

namespace Parade.Valid

variable (hf : F.Valid l m s)
include hf

theorem rank {w W} (hw : 0 ≤ w + F.shift W) :
    brank (F.T w W) = w + F.shift W :=
  ((hf.obj W).tape.rank hw).trans (by rw [(hf.obj W).mult, one_mul])

theorem zero_mem {w} (hw : 0 < w) : 0 ∈ F.domain w :=
  hf.score.zero_mem hw

theorem upper {w} (hw : 0 < w) : Upper (F.domain w) :=
  hf.score.upper ⟨_, hf.zero_mem hw⟩

theorem euler_rank {w} (hw : 0 < w)
    {M : Matrix d d ℂ →ₗ[ℂ] ℂ} (hM : ∀ W : Width d, M W.complex.val = F.shift W) :
    euler brank (F.domain w) (F.T w) = fun W => w + M W := by
  simpa only [Complex.ofReal_one,mul_one] using
    euler_scale_score (f := brank) (hf.upper hw) (F.T w) M hM w 1
      (fun W h => by rw [hf.rank (le_of_lt h), mul_one])

theorem vertical {w} (hw : 0 < w) : s.Vertical (F.domain w) (F.T w) where
  upper := hf.upper hw
  zero := hf.zero_mem hw
  pencil := hf.tape (hf.upper hw).nonempty
  neutral W hW := (hf.obj W).tape.neutral (le_of_lt hW)
  affine := by
    obtain ⟨M,hM⟩ := hf.score.repr
    exact ⟨M, by simp [hf.euler_rank hw hM]⟩

variable [SetupPricesAPI] [RatesAPI] (h : Fair l m)
include h

private theorem rk (w) {f} (ho : l.SlotOK 0 f) (W) :
    brank (F.slot w f W) = f.mass :=
  ((hf.obj W).fair_slot h (ho.all_width _)).1

private theorem dg (w) {f} (ho : l.SlotOK 0 f) (W) :
    bdeg (F.slot w f W) = l.slotCost f + (w + F.shift W - f.mass) * f.moment :=
  ((hf.obj W).fair_slot h (ho.all_width _)).2

theorem facts : F.Facts l s where
  tape_rank hw := hf.rank (le_of_lt hw)
  vertical := hf.vertical
  tape_gram M hM _ hw x y := by simp [vgram,dxy,hf.euler_rank hw hM]
  rank := hf.rk h
  degree := hf.dg h
  horizontal w _ ho hp :=
    ⟨hf.slot w ho, by rwa [hf.rk h w ho]⟩
  slot_gram M hM w f ho _ x y := by
    rw [gram_scale_score M hM (l.slotCost f + (w - f.mass) * f.moment) f.moment,
        hf.rk h w ho]
    intro W
    rw [hf.dg h w ho]
    ring

end Parade.Valid

theorem ParadeAPI.of_rates [SetupPricesAPI] [RatesAPI] : ParadeAPI where
  facts h _ _ _ _ hf := hf.facts h.fair

end OAI.NumberTheory.Langlands.FundamentalCurve
