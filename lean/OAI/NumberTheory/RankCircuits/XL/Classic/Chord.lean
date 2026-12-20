module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Domain
public import OAI.NumberTheory.RankCircuits.XL.Classic.Music
public import Mathlib.NumberTheory.ModularForms.Bounds

/-! Adelic Petersson product with a cusp form. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open CongruenceSubgroup ModularForm UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open Auto

namespace Music
open Floor MeasureTheory Filter
open scoped ComplexConjugate

variable (f t : Music)

def beat (x : X) := petersson 2 (f x.2).val (t x.2).val x.1

theorem beat_smul (g : QG) (x : X) : beat f t (g • x) = beat f t x := by
  simp only [beat, Floor.snd_smul, Floor.fst_smul, Sect.equiv, Tone.smul_def, Tone.val_slash]
  rw [slash_rat, slash_rat 2 (t x.2).val, petersson_slash, sigma_apply (rational_pos _),
    sub_self, zpow_zero, one_mul, ← arch_apply, map_inv, inv_smul_smul]

theorem continuousBeat : Continuous (beat f t) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  apply ContinuousAt.congr
    ((petersson_continuous 2 (f x.2).tuned.holo.continuous
      (t x.2).tuned.holo.continuous).comp continuous_fst).continuousAt
  filter_upwards [(continuous_snd.tendsto x).eventually
    ((f.locally _).and (t.locally _))] with y hy
  simp [beat, hy.1, hy.2]

private theorem bound_pair (a b : Tone) :
    ∃ C : ℝ, a.Cusp → ∀ z, ‖petersson 2 a.val b.val z‖ ≤ C := by
  by_cases hc : a.Cusp
  · obtain ⟨M,hM,ha⟩ := a.level
    obtain ⟨N,hN,hb⟩ := b.level
    obtain ⟨C,hC⟩ := CuspFormClass.petersson_bounded_left 2 Γ(M*N)
      (a.cuspForm (ha.mono (gamma_le (dvd_mul_right ..))) hc)
      (b.form (hb.mono (gamma_le (dvd_mul_left ..))))
    exact ⟨C, fun _ => hC⟩
  · exact ⟨0, fun h => (hc h).elim⟩

theorem boundBeat (hf : Cusp f) : ∃ C, ∀ x ∈ box, ‖beat f t x‖ ≤ C := by
  choose B hB using bound_pair
  have hc : Continuous (fun k => B (f k) (t k)) := by
    refine continuous_iff_continuousAt.mpr fun k => ?_
    change Tendsto _ _ _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [f.locally k, t.locally k] with y h h'
    rw [h,h']
  obtain ⟨C,hC⟩ := (isCompact_range continuous_ig).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C, fun x hx => (hB _ _ (hf x.2) x.1).trans <|
    (le_abs_self _).trans (hC x.2 hx.2)⟩

def chord (f t : Music) := ∫ x in tiled, beat f t x ∂μ

theorem adjoint (g : GA) : chord f (g • t) = chord (g⁻¹ • f) t := by
  have h : chord (g • g⁻¹ • f) (g • t) = chord (g⁻¹ • f) t :=
    integral_shift (beat_smul (g⁻¹ • f) t) g
  rwa [smul_inv_smul] at h

theorem conj_chord : conj (chord f t) = chord t f := by
  rw [chord, chord, ← integral_conj]
  exact integral_congr_ae (.of_forall fun _ => (petersson_symm ..).symm)

variable {f}

theorem integrableBeat (hf : Cusp f) : Integrable (beat f t) (μ.restrict tiled) := by
  obtain ⟨C,h⟩ := boundBeat f t hf
  exact IntegrableOn.of_bound finiteTiled (continuousBeat f t).aestronglyMeasurable C <|
    (ae_restrict_mem measurableTiled).mono fun x hx => h x hx.1

def Cusp.chordL (hf : Cusp f) : Music →ₗ[ℂ] ℂ where
  toFun := chord f
  map_add' a b := by
    have : beat f (a+b) = beat f a + beat f b := by
      ext; simp [beat,petersson,mul_add,add_mul]
    rw [chord, this, integral_add' (integrableBeat _ hf) (integrableBeat _ hf)]
    rfl
  map_smul' c a := by
    have : beat f (c • a) = fun x => c * beat f a x := by
      funext x; simp only [beat,petersson,Sect.smul_apply,map_smul,Pi.smul_apply,smul_eq_mul]
      ring
    rw [chord, this, integral_const_mul]
    rfl

theorem Cusp.neglect (hf : Cusp f) (h : chord f f = 0) : f = 0 := by
  have hn (x : X) : (‖beat f f x‖ : ℂ) = beat f f x := by
    unfold beat petersson
    simp [abs_of_pos x.1.im_pos, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
  have hz : ∫ x in tiled, ‖beat f f x‖ ∂μ = 0 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp_rw [hn, Complex.ofReal_zero]
    exact h
  have ae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => norm_nonneg _)
    (integrableBeat f hf).norm).mp hz
  have e := ae_zero (beat_smul f f) (continuousBeat f f)
    (ae.mono fun _ h => norm_eq_zero.mp h)
  refine Sect.ext fun k => Tone.val_inj ?_
  funext z
  simpa [beat, petersson, zpow_ofNat, sq, z.im_pos.ne'] using congrFun e (z,k)

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
