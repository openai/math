module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Beam.Thin
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.Pay
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.Charged
public import OAI.MeasureTheory.Langlands.AddsTo
import OAI.NumberTheory.Langlands.RectLayer
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.FlagOps

/-!
# Pairing rebates and charging

A transmission can gain on intersections. Integrating these gains over
the levels of two flags gives the rebate in comparing pairings. If a fee
charges for gains, the sum of rebates is controlled by tolls.

All estimates here on bounded flags, allowing different symmetric ranges.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open MeasureTheory.Langlands

open _root_.MeasureTheory

variable {S : Static} {X : Screen S} {A : Alphabet} {M N : ℝ}

namespace Beam

section One

variable {Y : Screen S} (b : Beam X Y)

theorem gain_comm (x y : X.Cut A) : b.gain x y = b.gain y x := by
  rw [gain, gain, inf_comm x y, inf_comm (b.cut x)]

theorem gain_of_le {x y : X.Cut A} (h : x ≤ y) : b.gain x y = 0 := by
  rw [gain, inf_of_le_left h, inf_of_le_left (b.monotone h), sub_self]

/-- Pairing rebate (used for bounded flags). -/
@[expose] def rebate (F G : X.Flag A) : ℝ :=
  ∫ z : ℝ × ℝ, b.gain (F.ge z.1) (G.ge z.2)

theorem rebate_nonneg (F G : X.Flag A) : 0 ≤ b.rebate F G :=
  integral_nonneg fun _ => b.gain_nonneg _ _

theorem rebate_comm (F G : X.Flag A) : b.rebate F G = b.rebate G F := by
  rw [rebate, rebate, Measure.volume_eq_prod, ← integral_prod_swap]
  exact integral_congr_ae (ae_of_all _ fun z => b.gain_comm ..)

@[simp] theorem rebate_self (F : X.Flag A) : b.rebate F F = 0 := by
  rw [rebate, ← integral_zero (α := ℝ × ℝ) (μ := volume) (G := ℝ)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rcases le_total z.2 z.1 with h|h
  · exact b.gain_of_le (F.ge_antitone h)
  · rw [gain_comm]
    exact b.gain_of_le (F.ge_antitone h)

theorem Exact.rebate_eq_zero {b : Beam X Y} (h : b.Exact) (F G : X.Flag A) :
    b.rebate F G = 0 := by
  simp [rebate, gain, h.inf]

@[simp] theorem gain_push {B} (p : Port A B) (x y : X.Cut A) :
    b.gain (X.push p x) (X.push p y) = b.gain x y := by
  simp [gain, ← Rack.push_inf]

@[simp] theorem rebate_run {B} (p : Port A B) (F G : X.Flag A) :
    b.rebate (X.run p F) (X.run p G) = b.rebate F G := by
  simp [rebate]

private theorem rectLayer_flag (F G : X.Flag A) (z : ℝ × ℝ) :
    (b.flag F).rectLayer (b.flag G) rk z -
      b.gain (F.ge z.1) (G.ge z.2) =
      F.rectLayer G (fun x => rk (b.cut x)) z := by
  simp only [Score.rectLayer, ge_flag, gain, cut_top]
  ring

private theorem gain_vanish {F : X.Flag A} (hf : F.InRange (-M) M)
    {t : ℝ} (ht : t ∉ Set.Ioc (-M) M) (y : X.Cut A) :
    b.gain (F.ge t) y = 0 := by
  rcases le_or_gt t (-M) with hl|hl
  · rw [gain_comm]
    apply b.gain_of_le
    exact le_top.trans (by simpa [hl] using hf.1 t)
  · have hu : ¬ t ≤ M := fun h => ht ⟨hl,h⟩
    exact b.gain_of_le (le_trans (by simpa [hu] using hf.2 t) bot_le)

theorem addsTo_rebate {F G : X.Flag A} (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hf : F.InRange (-M) M) (hg : G.InRange (-N) N) :
    AddsTo ((bandVol M).prod (bandVol N))
      (fun z => b.gain (F.ge z.1) (G.ge z.2)) (b.rebate F G) := by
  constructor
  · let := Ranked.metricSpace (X.Cut A)
    let := Ranked.metricSpace (Y.Cut A)
    have hi := (Score.addsTo_rectLayer hm hn (b.flag_inRange hf) (b.flag_inRange hg)).integrable
    have hj := F.toScore.integrable_rectLayer G ((bandVol M).prod (bandVol N))
      (r := fun x => rk (b.cut x)) (continuous_rk.comp (b.lip A).continuous) (b := 1)
      (fun x => by rw [abs_of_nonneg (rk_nonneg _)]; exact Y.rk_le_one _)
    exact (hi.sub hj).congr (ae_of_all _ fun z => sub_eq_iff_eq_add'.mpr
      (sub_eq_iff_eq_add.mp (b.rectLayer_flag F G z)))
  · rw [rebate, bandVol, bandVol, Measure.volume_eq_prod, Measure.prod_restrict]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
    intro z hz
    by_cases h : z.1 ∈ Set.Ioc (-M) M
    · rw [gain_comm]
      exact b.gain_vanish hg (fun h' => hz ⟨h,h'⟩) _
    · exact b.gain_vanish hf h _

private theorem addsTo_transmission {F G : X.Flag A} (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hf : F.InRange (-M) M) (hg : G.InRange (-N) N) :
    AddsTo ((bandVol M).prod (bandVol N))
      (F.rectLayer G (fun x => rk (b.cut x)))
      ((b.flag F).pair (b.flag G) - b.rebate F G) :=
  ((Score.addsTo_rectLayer hm hn (b.flag_inRange hf) (b.flag_inRange hg)).sub
    (b.addsTo_rebate hm hn hf hg)).congr (b.rectLayer_flag F G)

end One

variable {ι : Type*} [Fintype ι] {Y : ι → Screen S}
  (b : ∀ i, Beam X (Y i)) (w : ι → ℝ)
  {F G : X.Flag A} {δ : ℝ}

private theorem addsTo_residual (c : ℝ) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hf : F.InRange (-M) M) (hg : G.InRange (-N) N) :
    AddsTo ((bandVol M).prod (bandVol N))
      (F.rectLayer G (residual b w c))
      (c * F.pair G - ∑ i, w i * (((b i).flag F).pair ((b i).flag G) - (b i).rebate F G)) := by
  refine (((Score.addsTo_rectLayer hm hn hf hg).const_mul c).sub
    (AddsTo.finsetSum _ (fun i _ => ((b i).addsTo_transmission hm hn hf hg).const_mul _))
    ).congr ?_
  intro z
  unfold residual
  rw [Score.rectLayer_sub, Score.rectLayer_mul,
    Score.rectLayer_finsetSum _ _ _ (fun i x => w i * rk ((b i).cut x))]
  simp only [Score.rectLayer_mul]

theorem pair_sub_rebate_of_rk (c : ℝ) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hf : F.InRange (-M) M) (hg : G.InRange (-N) N)
    (hr : ∀ x : X.Cut A, |(∑ i, w i * rk ((b i).cut x)) - c * rk x| ≤ δ) :
    |(∑ i, w i * (((b i).flag F).pair ((b i).flag G) - (b i).rebate F G)) -
      c * F.pair G| ≤ 9*δ*M*N := by
  have h : ∀ x : X.Cut A, |residual b w c x| ≤ δ :=
    fun x => by rw [residual, abs_sub_comm]; apply hr
  rw [abs_sub_comm]
  exact ((addsTo_residual b w c hm hn hf hg).abs_le
    (addsTo_bandVol_prod_const hm hn _) (F.abs_rectLayer G h)).trans (le_of_eq (by ring))

variable {b w}

theorem Thin.pair_sub_rebate {c : ℝ} (h : Thin b w c) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hf : F.InRange (-M) M) (hg : G.InRange (-N) N) :
    |(∑ i, w i * (((b i).flag F).pair ((b i).flag G) - (b i).rebate F G)) -
      c * F.pair G| ≤ 3 * residual b w c (⊤ : X.Cut A) * M*N := by
  rw [abs_sub_comm]
  refine ((addsTo_residual b w c hm hn hf hg).abs_le
    (addsTo_bandVol_prod_const hm hn (3/4 * residual b w c (⊤ : X.Cut A))) ?_
    ).trans (le_of_eq (by ring))
  intro z
  obtain ⟨hl,hu⟩ := F.rectLayer_bounds G h.monotone (h.residual_nonneg _) z
  exact abs_le.mpr ⟨hl, hu.trans (by linarith [h.residual_nonneg (⊤ : X.Cut A)])⟩

theorem Balanced.pair_sub_rebate (h : Balanced b w δ) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hf : F.InRange (-M) M) (hg : G.InRange (-N) N) :
    |(∑ i, w i * (((b i).flag F).pair ((b i).flag G) - (b i).rebate F G)) -
      F.pair G| ≤ 7*δ*M*N := by
  have habs : |F.pair G| ≤ M*N := (Score.abs_pair_band hm hn hf hg).trans
    (mul_le_of_le_one_right (mul_nonneg hm hn) (X.rk_le_one _))
  refine (abs_sub_le _ ((1+δ) * F.pair G) _).trans ?_
  calc
    _ ≤ 3 * (2*δ) * M*N + δ*(M*N) := add_le_add
      ((h.toThin.pair_sub_rebate hm hn hf hg).trans (by gcongr; apply h.residual_le))
      (by
        rw [add_mul, one_mul, add_sub_cancel_left, abs_mul, abs_of_nonneg h.δ_nonneg]
        exact mul_le_mul_of_nonneg_left habs h.δ_nonneg)
    _ = _ := by ring

theorem Balanced.pair_self_sub (h : Balanced b w δ) (hm : 0 ≤ M)
    (hf : F.InRange (-M) M) :
    |(∑ i, w i * ((b i).flag F).pair ((b i).flag F)) - F.pair F| ≤ 7*δ*M^2 := by
  simpa [sq, mul_assoc] using h.pair_sub_rebate hm hm hf hf

end Beam

namespace Fee.Charges

variable {ι : Type*} [Fintype ι] {Y : ι → Screen S}
  {b : ∀ i, Beam X (Y i)} {w : ι → ℝ} {p : Fee X}
  {F G : X.Flag A} (h : p.Charges b w)
include h

theorem gain_le (x y : X.Cut A) :
    (↑(∑ i, w i * (b i).gain x y) : EReal) ≤ p.bill x + p.bill y :=
  (le_add_of_nonneg_left (add_nonneg (p.bill_nonneg _) (p.bill_nonneg _))).trans (h x y)

theorem rebate_le (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hf : F.InRange (-M) M) (hg : G.InRange (-N) N) :
    (↑(∑ i, w i * (b i).rebate F G) : EReal) ≤
      ↑(2*N : ℝ) * p.toll M F + ↑(2*M : ℝ) * p.toll N G := by
  have hx : Accrues (bandVol M) (fun t => p.bill (F.ge t)) (p.toll M F) := p.toll_accrues hf
  have hy : Accrues (bandVol N) (fun t => p.bill (G.ge t)) (p.toll N G) := p.toll_accrues hg
  have ha := (hx.prod_fst (bandVol N)).add (hy.prod_snd (bandVol M))
  rw [bandVol_mass hn, bandVol_mass hm] at ha
  exact (AddsTo.finsetSum _ (fun i _ => ((b i).addsTo_rebate hm hn hf hg).const_mul _
    )).accrues.mono ha (fun z => h.gain_le _ _)

end Fee.Charges
end OAI.NumberTheory.Langlands.GaloisReciprocity
