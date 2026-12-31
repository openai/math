module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.LensLaw.LensAge
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Opposite-end layer intersection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open _root_.MeasureTheory

variable {S : Static} {A : Alphabet}

/-- Two depth cuts in independent clocks. -/
private theorem depth_meet {R : Screen S} {r s : R.Flag A}
    (hr : R.Bare r) (hs : R.Bare s)
    (hl : r.pairLaw s = ageLaw.prod ageLaw)
    (u v : S.Flag A) (hu : u.InRange 0 1) (hv : v.InRange 0 1) :
    rk (R.depth r u ⊓ R.depth s v) = u.pair v := by
  let test := Set.Ici (0:ℝ) ×ˢ Set.Ici (0:ℝ)
  have ht : MeasurableSet test := measurableSet_Ici.prod measurableSet_Ici
  let add : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) := fun p => p.1 + p.2
  have hadd : Measurable add := measurable_fst.add measurable_snd
  have prob (x y : ℝ) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
      (ageLaw.prod ageLaw) ((fun z => (z, (x, y))) ⁻¹' add ⁻¹' test) =
        ENNReal.ofReal (x * y) := by
    have : (fun z => (z, (x, y))) ⁻¹' add ⁻¹' test =
        Set.Ici (-x) ×ˢ Set.Ici (-y) := by
          ext z
          change (0 ≤ z.1 + x ∧ 0 ≤ z.2 + y) ↔ -x ≤ z.1 ∧ -y ≤ z.2
          rw [neg_le_iff_add_nonneg, neg_le_iff_add_nonneg]
    rw [this, Measure.prod_prod, ageLaw_Ici, ageLaw_Ici, neg_neg, neg_neg,
      min_eq_left hx.2, min_eq_left hy.2, ENNReal.ofReal_mul hx.1]
  have ae : ∀ᵐ p ∂(u.pairLaw v), p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 := by
    rw [← Score.law_pairGrid]
    exact (((u.realizes_fst v).inRange_iff ..).mp hu).and
      (((u.realizes_snd v).inRange_iff ..).mp hv)

  rw [Screen.depth, Screen.depth, ← Score.pairLaw_real_Ici_prod_Ici, measureReal_def,
    hr.pairLaw_add_play hs, hl, Measure.map_apply hadd ht,
    Measure.prod_apply_symm (hadd ht), Score.pair,
    integral_eq_lintegral_of_nonneg_ae
      (ae.mono fun _ hp => mul_nonneg hp.1.1 hp.2.1)
      (measurable_fst.mul measurable_snd).aestronglyMeasurable]
  exact congrArg ENNReal.toReal (lintegral_congr_ae (ae.mono fun _ hp => prob _ _ hp.1 hp.2))

namespace Surface.LensLaw

variable {K : Sky} {F : Surface K S}

theorem hit_layer (l : F.LensLaw) (s : F.SlotLaw)
    {X Y : Shape K} {d : Shot} (h : d.On X Y)
    (u v : S.Flag A) (hu : u.InRange 0 1) (hv : v.InRange 0 1) :
    F.hit d (F.layer X u) (F.layer Y v) = d.area X Y * u.pair v := by
  rw [hit, s.cut_layer, s.cut_layer]
  by_cases zero : d.area X Y = 0
  · rw [zero, zero_mul, zero_mul]
  congr 1
  have rank : (F.lens d X Y).screen.rank = 1 := by
    apply mul_left_cancel₀ zero
    rw [mul_one, l.mul_lens_rank h]
  have right := l.isAge_right (A := A) s h
  refine depth_meet (l.isAge_left s h).bare right.bare ?_ u v hu hv
  rw [l.pairLaw_age_left s h, right.law, rank, Real.toNNReal_one, one_smul]

end Surface.LensLaw

end OAI.NumberTheory.Langlands.GaloisReciprocity
