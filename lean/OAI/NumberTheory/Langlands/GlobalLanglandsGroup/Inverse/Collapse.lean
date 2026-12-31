module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Packet
public import OAI.NumberTheory.Langlands.RS.AutoFactorization.AutoFactorAPI
public import OAI.NumberTheory.Langlands.RS.IntegralFactorization.IntegralFactorAPI
public import OAI.NumberTheory.Langlands.RS.UnfoldAPI
public import OAI.NumberTheory.Langlands.MGL.MirabolicAPI
import OAI.NumberTheory.Langlands.TensorFourier
import OAI.NumberTheory.Langlands.PureRapid
import OAI.NumberTheory.Langlands.Tilde
import OAI.NumberTheory.Langlands.RS.Factored.FactoredTilde
import OAI.Analysis.Langlands.LaplaceGrowth
import OAI.NumberTheory.Langlands.RealizationBasic
import OAI.NumberTheory.Langlands.MGL.QuotBasic

/-!
# Unfolding the waves
-/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse

open Analysis.Langlands

open _root_.MeasureTheory Filter RS MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
  [HaveUnfolding F]
  {ψ : AddCharacter (Adele F)} {W φ : MGL n (Adele F) → ℂ}
  {Φ : ∀ v : Place F, (Fin n → v.Comp) → ℂ}

omit [NeZero n] [HaveUnfolding F] in
private lemma as_fold {Ψ} (hs : ∀ t g, φ (split n F t * g) = φ g) :
    scalarWave (wave W Ψ) φ = fold (theta W Ψ) φ :=
  funext fun t ↦ (fold_split_inv _ hs t).symm

private lemma zero_mass (hψ : ψ.IsGlobal) (hw : IsGoodWhittaker ψ W)
    (hΦ : IsPureSB Φ) (hφ : IsModerate φ) (hn : whittakerCoeff ψ⁻¹ φ = 0)
    (a : ℝ) :
    energy (fold (theta W (Adele.tensor Φ)) φ) a = 0 := by
  obtain ⟨hc, h⟩ := HaveUnfolding.unfold_theta (NeZero.pos _) hψ hw
    hΦ.continuous hΦ.rapid hφ
  obtain ⟨b, hb⟩ := eventually_atTop.1 (eventually_comap.1 h)
  obtain ⟨d, hd⟩ := exists_gt (max b (a / 2))
  have hσ := (max_lt_iff.mp hd).2
  have hi (z : ℂ) (hz : z.re = d) := hb d ((max_lt_iff.mp hd).1.le) z hz
  rw [energy, show a = 2 * (a / 2) by ring,
    plancherel_poly (F := fun _ ↦ 0) hc
      (show d ∈ Set.Icc (a / 2 - 1) d from ⟨(by linarith), le_rfl⟩) ?_
      (differentiableOn_const _) ⟨0, 0, by simp⟩ ⟨by linarith, hσ⟩]
  · simp
  · intro z hz
    obtain ⟨hz, _, e⟩ := hi z hz
    rw [hn] at e
    simp [ieq, ieqFn] at e
    simpa only [LaplaceIntegrable, laplace, smul_eq_mul, mul_comm] using And.intro hz e.symm

private lemma unfolds [IntegralFactorization F] {w u : Pieces F n} {c}
    (hψ : ψ.IsGlobal) (hw : IsGoodWhittaker ψ W)
    (hΦ : IsPureSB Φ) (hφ : IsModerate φ)
    (he : Factored W w 1) (he' : Factored (whittakerCoeff ψ⁻¹ φ) u c)
    (hwh : ∀ v, (ψ.loc v).IsWhittaker (w v))
    (hwh' : ∀ v, ((ψ⁻¹).loc v).IsWhittaker (u v)) :
    Unfolds (uq F n) w u Φ c (fold (theta W (Adele.tensor Φ)) φ) := by
  obtain ⟨hc, h⟩ := HaveUnfolding.unfold_theta (NeZero.pos _) hψ hw
    hΦ.continuous hΦ.rapid hφ
  refine ⟨hc, ?_⟩
  filter_upwards [h] with z hz _ l hp
  obtain ⟨hi, hj, hl⟩ := hz
  have e := IntegralFactorization.eq .equal he he' hwh (by simpa using hwh') hΦ hj hp
  rw [one_mul] at e
  simpa only [LaplaceIntegrable, laplace, smul_eq_mul, mul_comm] using And.intro hi (hl.trans e)

variable [HaveAutoGrowth]

omit [HaveUnfolding F] in
private lemma moderate {σ : HilbDual (MGL n (Adele F))}
    (r : AutoRealization σ.rep) (y) : IsModerate (r.form y) := by
  obtain ⟨d, D, C, _, h⟩ := r.growth σ.unitary
  obtain ⟨m, hm, hy⟩ := σ.rep.exists_level y
  refine ⟨r.continuous y, r.rational y,
    D, max 1 (C * m^d * σ.rep.aSemi d y), lt_max_of_lt_left zero_lt_one, fun g ↦ ?_⟩
  refine (h m hm y hy g).trans ?_
  apply le_trans _ <| mul_le_mul_of_nonneg_right (le_max_right ..)
    (pow_nonneg (height_pos g).le _)
  exact le_of_eq (by ring)

theorem collapse [IntegralFactorization F] [AutoFactorization F] [HaveMirabolic F] :
    Collapse F n := by
  intro S π ψ W w p r σ x φ h D hD
  obtain ⟨hs, d, hg, hx, y, R, hy, rfl⟩ := h
  have hψ := p.input.global
  have hφ := moderate R y
  unfold WaveRow.a
  rw [as_fold (R.split_inv hs y)]
  by_cases hn : whittakerCoeff ψ⁻¹ (R.form y) = 0
  · exact Or.inl (zero_mass hψ p.input.good r.sb hφ hn)
  right
  obtain ⟨u, c, h⟩ := AutoFactorization.factor hψ.inv d hx hy hn
  refine ⟨u, c, partner_of_factors h hD hx hg,
    unfolds hψ p.input.good r.sb hφ p.factored h.factored p.wh h.wh, ?_⟩
  unfold WaveRow.a'
  rw [as_fold, r.sb.fourierGlobalVec hψ]
  · have e : whittakerCoeff ψ⁻¹⁻¹ (R.form y ∘ contragredient) =
        tilde (whittakerCoeff ψ⁻¹ (R.form y)) :=
      HaveMirabolic.coeff_tilde hψ.inv hφ.continuous hφ.rat
    exact unfolds hψ.inv p.good (r.sb.fourier hψ)
      (HaveUnfolding.moderate_contra hφ) p.factored.tilde (e ▸ h.factored.tilde)
      (fun v ↦ by simpa using (p.wh v).tilde)
      (fun v ↦ by simpa using (h.wh v).tilde)
  · intro t g
    rw [Function.comp_apply, map_mul, contragredient_split, R.split_inv hs]
    rfl

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse
