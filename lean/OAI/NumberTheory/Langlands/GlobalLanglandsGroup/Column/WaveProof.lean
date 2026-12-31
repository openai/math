module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.WaveTotal
public import OAI.NumberTheory.Langlands.MGL.MirabolicAPI
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Column.BaseRow
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Column.Upper
import OAI.NumberTheory.Langlands.MGL.LastRow
import OAI.NumberTheory.Langlands.MGL.BasicLemmas
import OAI.NumberTheory.Langlands.AdelicRational
import OAI.NumberTheory.Langlands.AdelicHeight
import OAI.NumberTheory.Langlands.VecHeight
import OAI.NumberTheory.Langlands.MGL.QuotBasic
import OAI.NumberTheory.Langlands.TensorFourier
import OAI.NumberTheory.Langlands.PureRapid
import OAI.NumberTheory.Langlands.AdeleStrongApproximation
import OAI.NumberTheory.Langlands.MGL.ThetaLemmas

/-!
# Total wave gap

Verifies the upper cutoff condition and regular rapid decay for waves.
Uses the nonzero mirabolic value somewhere to choose the row test,
then combines the lower and upper bounds.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Column

open Filter _root_.MeasureTheory _root_.NumberField Topology MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {S : Finset (FinPlace F)}
  {ψ : AddCharacter (Adele F)}

local notation "G" => MGL n (Adele F)
local notation "A" => Fin n → Adele F

variable [NeZero n] {W : MGL n (Adele F) → ℂ} [HaveTheta F]

lemma cutoff (h : WaveInput ψ W) : Cutoff (RS.tilde W) where
  central z := by
    obtain ⟨c, hc, e⟩ := h.central z⁻¹
    refine ⟨c, hc, fun g => ?_⟩
    unfold RS.tilde
    rw [map_mul, contragredient_scalar, ← mul_assoc,
      ← map_inv, ← Matrix.GeneralLinearGroup.scalar_commute, e]
  bound L hL B hB := by
    let Φ := L.indicator (fun _ => (B : ℂ))
    have hr : Adele.Rapid Φ := by
      intro d
      obtain ⟨c, hc⟩ := hL.bddAbove_image
        ((continuous_const (y := B)).mul (Adele.continuous_vecHeight.pow d)).continuousOn
      refine ⟨max 1 c, by positivity, fun x => ?_⟩
      by_cases hx : x ∈ L
      · simpa [Φ, hx, abs_of_nonneg hB] using (hc ⟨x, hx, rfl⟩).trans (le_max_right 1 c)
      · simp [Φ, hx]
    have hw := HaveTheta.tilde h.good
    have hc := HaveTheta.equal_compact (NeZero.pos n) hw hr
    obtain ⟨D, hD⟩ := HaveTheta.theta_decay (NeZero.pos n) hw 0
    filter_upwards [eventually_ge_atTop D] with s hs
    obtain ⟨C, -, he⟩ := hD s hs Φ hr
    refine ⟨C, fun f hsub hb g => ?_⟩
    have hd (g) : ‖RS.tilde W g * f (lastRow g)‖ ≤
        ‖RS.tilde W g * Φ (lastRow g)‖ := by
      rw [norm_mul, norm_mul]
      gcongr
      by_cases hf : f (lastRow g) = 0
      · simp [hf]
      · simpa [Φ, hsub hf, abs_of_nonneg hB] using hb (lastRow g)
    have hbound := he g
    rw [pow_zero, one_mul] at hbound
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (detNorm_pos g).le _))
      hbound
    exact ((hc.of_le hd).norm_le g).trans (hc.nSeriesAbs_le hd g)

lemma rapid (hψ : ψ.IsGlobal) (hw : IsGoodWhittaker ψ W)
    {Φ : A → ℂ} (hc : Continuous Φ) (hr : Adele.Rapid Φ) :
    IsWave (wave W Φ) := by
  let s : ℝ → G := fun t => split n F (.ofAdd t)
  have cs : Continuous s := continuous_split.comp continuous_ofAdd
  have hs := HaveTheta.equal (NeZero.pos n) hw hc hr
  refine ⟨hs.continuous_nSeries.comp
    ((cs.comp continuous_fst).mul (continuous_centered.comp continuous_snd)), ?_, ?_, ?_⟩
  · intro t γ g
    rw [wave, wave, map_mul, centered_rat, (split_commute _ _).left_comm]
    exact hs.nSeries_rat hψ _ _
  · intro t u g
    rw [wave, wave, map_mul, centered_split, one_mul]
  intro T hT d
  obtain ⟨b, hb⟩ := hs.decay d
  obtain ⟨C, hC, he⟩ := hb b le_rfl
  have hd : Continuous fun t => (height (s t) ^ d) / Real.exp (t * b) :=
    ((continuous_height.comp cs).pow d).div
      (Real.continuous_exp.comp (continuous_id'.mul continuous_const))
      (fun t => (Real.exp_pos _).ne')
  obtain ⟨A₀, hA⟩ := hT.bddAbove_image hd.continuousOn
  refine ⟨C * A₀, fun t ht g => ?_⟩
  let k := s t * centered g
  have hmul : k * (s t)⁻¹ = centered g := by
    rw [show k = centered g * s t from (split_commute _ _).eq, mul_inv_cancel_right]
  have hq := qheight_mul_le k (s t)⁻¹
  rw [hmul, height_inv] at hq
  have hq0 := qheight_pos k
  have hv := height_pos (s t)
  have hk : detNorm k ^ b = Real.exp (t * b) := by
    simp [k, s, detNorm_split, detNorm_centered, Real.exp_mul]
  have hbd : qheight k ^ d * ‖wave W Φ t g‖ ≤ C / Real.exp (t * b) := by
    rw [le_div_iff₀ (Real.exp_pos _)]
    have h := he k
    rw [hk] at h
    refine le_trans ?_ h
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hs.compact.norm_le k) (pow_nonneg hq0.le _)) (Real.exp_pos _).le
  have := qheight_pos (centered g)
  calc
    _ ≤ ‖wave W Φ t g‖ * (qheight k * height (s t)) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ this.le hq _) (norm_nonneg _)
    _ = (qheight k ^ d * ‖wave W Φ t g‖) * height (s t) ^ d := by
      rw [mul_pow, ← mul_assoc, mul_comm _ (qheight k ^ d)]
    _ ≤ (C / Real.exp (t * b)) * height (s t) ^ d :=
      mul_le_mul_of_nonneg_right hbd (pow_nonneg hv.le _)
    _ = C * ((height (s t) ^ d) / Real.exp (t * b)) := by ring
    _ ≤ C * A₀ := mul_le_mul_of_nonneg_left (hA ⟨t, ht, rfl⟩) hC.le

variable [HaveMirabolic F]

lemma lower (h : WaveInput ψ W) :
    ∃ r : WaveRow n S, Lower W (Adele.tensor r.Φ) ∧
      HasCompactSupport (ψ.fourierGlobalVec (Adele.tensor r.Φ)) := by
  have he : ∃ g, mirabolicW W (centered g) ≠ 0 := by
    by_contra! hn
    have hz (g) : mirabolicW W g = 0 := by
      have hs := mirabolic_split h (logDet g) (centered g)
      rwa [split_mul_centered, hn, enorm_zero, enorm_eq_zero] at hs
    have hc := congrFun (HaveMirabolic.mirabolicW_coeff (NeZero.pos n) h.global h.good) 1
    exact h.ne (by rw [← hc]; simp [whittakerCoeff, hz])
  obtain ⟨g, hg⟩ := he
  let x := limit F • lastRow (centered g)
  have hx (v : FinPlace F) : Adele.vec v.toPlace x ≠ 0 := by
    have he : Adele.vec v.toPlace x =
        lastRow (Matrix.GeneralLinearGroup.map (Adele.eval v.toPlace).toRingHom (centered g)) := by
      rw [lastRow_map]
      funext i
      change limit F v.toPlace * _ = _
      rw [limit_finite, one_mul]; rfl
    rw [he]
    exact lastRow_ne_zero (NeZero.ne n) _
  obtain ⟨r, hr, hc⟩ := hit_row (S := S) h.global x (fun v _ => hx v)
  refine ⟨r, ⟨r.sb.continuous, ?_,
    HaveMirabolic.mirabolicW_continuous (NeZero.pos n) h.global h.good,
    g, mul_ne_zero hg (by change Adele.tensor r.Φ x ≠ 0; rw [hr]; exact one_ne_zero)⟩, hc⟩
  exact fun g => ((HaveTheta.equal_compact (NeZero.pos n) h.good r.sb.rapid).summable g).norm

public theorem total [IsFiniteMeasure (autoMeasure n F)] : WaveTotal F n := by
  intro ψ W h S
  have hF : CoverInput F := by
    obtain ⟨R, -, hR⟩ := Adele.exists_body_cover F
    refine ⟨_, Adele.isCompact_body F R, fun x => ?_⟩
    obtain ⟨a, ha⟩ := hR x
    exact ⟨_, ha, a, (sub_add_cancel _ _).symm⟩
  have hp (z : Fˣ) : detNorm (scalar (Fin n) (Idele.principal F z)) = 1 := by
    have he : rat (scalar (Fin n) z) = scalar (Fin n) (Idele.principal F z) :=
      Matrix.GeneralLinearGroup.map_scalar (algebraMap F (Adele F)) z
    rw [← he]
    exact detNorm_rat _
  obtain ⟨r, hl, hk⟩ := lower (S := S) h
  have hu := reflected_upper (cutoff h) hp (by
    rw [r.sb.fourierGlobalVec h.global]
    exact (r.sb.fourier h.global).continuous) hk
  filter_upwards [hl.gap h hF hu] with b hb C hC
  obtain ⟨y, hy⟩ := hb C hC
  obtain ⟨r', he⟩ := mod_row h.global r y
  refine ⟨r', rapid h.global h.good r'.sb.continuous r'.sb.rapid, ?_, ?_⟩
  · rw [WaveRow.a', r'.sb.fourierGlobalVec h.global]
    have hs := r'.sb.fourier h.global
    exact rapid h.global.inv (HaveTheta.tilde h.good) hs.continuous hs.rapid
  · rwa [WaveRow.a, WaveRow.a', he]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Column
