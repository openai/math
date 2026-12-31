module

public import OAI.Optimization.Langlands.Thermal.Arena
public import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.ScoreDegree
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Leg mass: grid, order and slice

Mass is signed pairing with a monotone transform ("dye"); this gives
its modulus sign. On each interval it is integrating the exponential.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {X Y : Score L} {a : ℝ}

theorem grid_mass {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω] {D : Grid Ω L}
    {f : Ω → ℝ} (rf : D.Realizes X f) {s : Set Ω} (hs : UpperEvent s)
    (ha : a ≠ 0) :
    mass a X (D.cut s) = ∫ ω in s, Real.exp (a * f ω) ∂D.law := by
  rw [mass, dye, (rf.map _ (mono_dye a)).pair_ind hs, integral_div,
    mul_div_cancel₀ _ ha]

theorem mass_eq (ha : a ≠ 0) (X : Score L) (x : L) :
    mass a X x = ∫ t, Real.exp (a * t) ∂(X.cutLaw x) := by
  have rf := X.realizes_fst (Score.ind x)
  have rg := X.realizes_snd (Score.ind x)
  have hs := rg.event_ge 1
  have h := grid_mass rf hs ha
  have e := rf.cutLaw hs
  simp only [rg.cut_ge, Score.ge_ind] at h e
  norm_num at h e
  rw [h, e, integral_map rf.meas.aemeasurable (by fun_prop)]

theorem mass_total (ha : a ≠ 0) (X : Score L) :
    mass a X ⊤ = ∫ t, Real.exp (a * t) ∂X.law := by
  rw [mass_eq ha, Score.cutLaw_top]

omit [Ranked L] [CutOK L] in
theorem dye_bounded (h : X.Bounded) (a : ℝ) : (dye a X).Bounded := h.map ..

omit [Ranked L] [CutOK L] in
theorem dye_mono (a : ℝ) (h : X ≤ Y) : dye a X ≤ dye a Y := by
  apply Score.le_iff_gt.mpr
  intro t
  rw [dye, dye, Score.gt_map, Score.gt_map]
  exact iSup₂_mono fun z _ => h z

@[simp] theorem mass_bot (a : ℝ) (X : Score L) : mass a X ⊥ = 0 := by simp [mass]

theorem cutpair_inc {x y : L} (hX : X.Bounded) (hY : Y.Bounded) (h : X ≤ Y) (hxy : x ≤ y) :
    X.pair (Score.ind y) - X.pair (Score.ind x) ≤
      Y.pair (Score.ind y) - Y.pair (Score.ind x) := by
  rw [← Score.mean_slice hX.l2.l1 hxy, ← Score.mean_slice hY.l2.l1 hxy]
  exact Score.mean_monotone (hX.l2.l1.slice _) (hY.l2.l1.slice _)
    (fun t => RankIcc.cut_mono _ (h t))

theorem mass_inc_pos {x y : L} (ha : 0 ≤ a)
    (hX : X.Bounded) (hY : Y.Bounded) (h : X ≤ Y) (hxy : x ≤ y) :
    mass a X y - mass a X x ≤ mass a Y y - mass a Y x := by
  simp only [mass, ← mul_sub]
  exact mul_le_mul_of_nonneg_left
    (cutpair_inc (dye_bounded hX a) (dye_bounded hY a) (dye_mono a h) hxy) ha

theorem mass_inc_neg {x y : L} (ha : a ≤ 0)
    (hX : X.Bounded) (hY : Y.Bounded) (h : X ≤ Y) (hxy : x ≤ y) :
    mass a Y y - mass a Y x ≤ mass a X y - mass a X x := by
  simp only [mass, ← mul_sub]
  exact mul_le_mul_of_nonpos_left
    (cutpair_inc (dye_bounded hX a) (dye_bounded hY a) (dye_mono a h) hxy) ha

theorem mass_super (ha : 0 ≤ a) (hX : X.Bounded) (x y : L) :
    mass a X x + mass a X y ≤ mass a X (x ⊔ y) + mass a X (x ⊓ y) := by
  simp only [mass, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (Score.supermodular_pair_ind (dye_bounded hX a).l2.l1 x y) ha

theorem mass_sub (ha : a ≤ 0) (hX : X.Bounded) (x y : L) :
    mass a X (x ⊔ y) + mass a X (x ⊓ y) ≤ mass a X x + mass a X y := by
  simp only [mass, ← mul_add]
  exact mul_le_mul_of_nonpos_left
    (Score.supermodular_pair_ind (dye_bounded hX a).l2.l1 x y) ha

theorem integrable_compact {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {K : Set Ω} (hK : IsCompact K) (ha : ∀ᵐ x ∂μ, x ∈ K) {f : Ω → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨b, hb⟩ := (hK.image hf.norm).bddAbove
  exact (integrable_const b).mono' hf.aestronglyMeasurable
    (ha.mono fun x hx => hb (Set.mem_image_of_mem _ hx))

theorem integrable_law (hX : X.Bounded) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f X.law := by
  obtain ⟨b, c, h⟩ := hX
  exact integrable_compact isCompact_Icc (Score.ae_mem_iff.mpr h) hf

theorem mass_constant (ha : a ≠ 0) (c : ℝ) (x : L) :
    mass a (Score.constant c) x = Real.exp (a * c) * rk x := by
  have r := (Score.ind x).realizes
  have s := r.event_ge 1
  have h := grid_mass ((Score.ind x).grid.realizes_constant c) s ha
  rw [setIntegral_const, ← Grid.rk_cut _ s, r.cut_ge, smul_eq_mul, mul_comm] at h
  simpa [not_le.mpr (zero_lt_one (α := ℝ))] using h

theorem mass_shift (ha : a ≠ 0) (X : Score L) (z : ℝ) (x : L) :
    mass a (X.addConst z) x = Real.exp (a * z) * mass a X x := by
  have r := X.realizes_fst (Score.ind x)
  have g := X.realizes_snd (Score.ind x)
  have e := g.cut_ge 1
  norm_num at e
  conv_lhs => arg 3; rw [← e]
  conv_rhs => rhs; arg 3; rw [← e]
  rw [grid_mass (r.addConst z) (g.event_ge 1) ha, grid_mass r (g.event_ge 1) ha]
  simp_rw [mul_add, Real.exp_add, integral_mul_const]
  exact mul_comm ..

theorem mass_slice (ha : a ≠ 0) (hX : X.Bounded)
    {x y : L} (hxy : x ≤ y) (z : RankIcc hxy) :
    mass a (X.slice hxy) z = mass a X z.val - mass a X x := by
  have cut : X.cutLaw z.val = X.cutLaw x + (X.slice hxy).cutLaw z := by
    apply Score.cutLaw_eq
    intro t
    rw [measureReal_add_apply, Score.cutLaw_real_Ici, Score.cutLaw_real_Ici, Score.ge_slice,
      RankIcc.rk_eq, RankIcc.val_inf, RankIcc.val_cut,
      inf_comm _ z.val, ← inf_sup_assoc_of_le _ z.lower, inf_left_comm _ (X.ge t),
      inf_eq_left.mpr z.upper]
    have h := rk_sup_add_rk_inf (X.ge t ⊓ z.val) x
    rw [inf_assoc, inf_eq_right.mpr z.lower] at h
    linarith
  have int := integrable_law hX (f := fun z => Real.exp (a * z)) (by fun_prop)
  simp only [mass_eq ha]
  rw [cut, integral_add_measure (int.mono_measure (X.cutLaw_le x))
    (int.mono_measure (((X.slice hxy).cutLaw_le z).trans (X.law_slice_le hxy))),
    add_sub_cancel_left]

theorem mass_strict (ha : a ≠ 0) (hX : X.Bounded) : StrictMono (mass a X) := by
  obtain ⟨b, c, lo, hi⟩ := hX
  intro x y h
  apply sub_pos.mp
  rcases le_total 0 a with hp | hp
  · refine lt_of_lt_of_le ?_ (mass_inc_pos hp (Score.bounded_constant b)
      ⟨b, c, lo, hi⟩ lo h.le)
    rw [mass_constant ha, mass_constant ha, ← mul_sub]
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr (rk_strictMono h))
  · refine lt_of_lt_of_le ?_ (mass_inc_neg hp ⟨b, c, lo, hi⟩
      (Score.bounded_constant c) hi h.le)
    rw [mass_constant ha, mass_constant ha, ← mul_sub]
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr (rk_strictMono h))

theorem mass_continuous [MetricSpace L] [RankMetric L] (a : ℝ) (hX : X.Bounded) :
    Continuous (mass a X) :=
  continuous_const.mul (Score.uniformContinuous_pair_ind (dye_bounded hX a).l2.l1).continuous

namespace Legs

variable {C : Climate} (F : Legs C L)

@[simp] theorem μ_bot (l) : F.μ l ⊥ = 0 := mass_bot _ _

@[simp] theorem out_bot : F.out ⊥ = 0 := by simp [out]

theorem μ_strict (l) : StrictMono (F.μ l) := mass_strict (C.a_ne l) (F.bounded l)

theorem μ_nonneg (l) (x) : 0 ≤ F.μ l x :=
  (F.μ_bot l).symm.trans_le ((F.μ_strict l).monotone bot_le)

theorem out_mono : Monotone F.out :=
  fun _ _ h => av_mono fun _ => (F.μ_strict _).monotone h

theorem out_nonneg (x) : 0 ≤ F.out x :=
  F.out_bot.symm.trans_le (F.out_mono bot_le)

theorem μ_sub (x y : L) :
    F.μ none (x ⊔ y) + F.μ none (x ⊓ y) ≤ F.μ none x + F.μ none y :=
  mass_sub (neg_nonpos.mpr (inv_nonneg.mpr C.rpos.le)) (F.bounded none) x y

theorem μ_super (i) (x y : L) :
    F.μ (some i) x + F.μ (some i) y ≤ F.μ (some i) (x ⊔ y) + F.μ (some i) (x ⊓ y) :=
  mass_super (inv_nonneg.mpr C.θpos.le) (F.bounded (some i)) x y

theorem out_super (x y : L) :
    F.out x + F.out y ≤ F.out (x ⊔ y) + F.out (x ⊓ y) := by
  simp only [out, ← Finset.expect_add_distrib]
  exact av_mono fun i => F.μ_super i x y

theorem gap_sub (x y : L) : F.gap (x ⊔ y) + F.gap (x ⊓ y) ≤ F.gap x + F.gap y := by
  simp only [gap]
  linarith [F.μ_sub x y, F.out_super x y]

theorem shift_μ (k : C.Leg → ℝ) (l x) :
    (F.shift k).μ l x = Real.exp (C.a l * k l) * F.μ l x :=
  mass_shift (C.a_ne _) _ _ _

end Legs

end OAI.Optimization.Langlands.Thermal
