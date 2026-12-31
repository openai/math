module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.Melody
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.Recorded
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.Recognition
public import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.TranslatesOps
import OAI.NumberTheory.Langlands.TranslatesBasic
import OAI.ArithmeticGeometry.Langlands.HeightProof.Denominator
import OAI.NumberTheory.Langlands.FinPlace.GlobalCyclo
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Capturing power data in a geometric function

Apply the height criterion from P7 after an integral cyclotomic twist.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse

open WeightMonodromy
open _root_.Filter Real FRep

variable {p : ℕ} [Fact p.Prime]

open ArithmeticGeometry.Langlands.HeightProof

private lemma normalize (B C D : ℝ) (hD : 0 ≤ D) :
    ∃ C' : ℝ, ∀ᶠ x in atTop, D*x + B*x^C ≤ x^C' := by
  let a := max C 1
  refine ⟨a+1, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop (D+|B|)] with x hx h
  have hx0 : 0 < x := by linarith
  calc
    _ ≤ D*x^a + |B| * x^a := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left ((rpow_one x).symm.le.trans
          (rpow_le_rpow_of_exponent_le hx.le (le_max_right _ _))) hD
      · exact mul_le_mul (le_abs_self B)
          (rpow_le_rpow_of_exponent_le hx.le (le_max_left _ _))
          (by positivity) (abs_nonneg _)
    _ ≤ _ := by rw [← add_mul, rpow_add hx0, rpow_one, mul_comm (x^a)]; gcongr

private lemma log_large :
    Tendsto (fun v : FinPlace ℚ => log v.q) cofinite atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp FinPlace.tendsto_q_cofinite)

private lemma lift {E : Type} [Field E] [NumberField E]
    (i : E →+* QpBar p) (j : E →ₐ[ℚ] AlgClosure ℚ) :
    ∃ I : AlgClosure ℚ →+* QpBar p, ∀ a, I (j a) = i a := by
  let := i.toAlgebra
  let := j.toAlgebra
  have : Algebra.IsAlgebraic E (AlgClosure ℚ) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) _
  let I : AlgClosure ℚ →ₐ[E] QpBar p := IsAlgClosed.lift
  exact ⟨I.toRingHom, I.commutes⟩

variable [PeriodRings] [GeoAPI] [Height]

private lemma capture_of_height {f : AbsGal ℚ → QpBar p}
    (hf : FrobeniusFunction f) {E : Type} [Field E] [NumberField E]
    (i : E →+* QpBar p) (d : ℕ) (C : ℝ)
    (hh : ∀ᶠ v : FinPlace ℚ in cofinite,
      let x := (v.q : QpBar p)^d * f v.aFrob
      x ∈ Set.range i ∧ IsIntegral ℤ x ∧ weilHeight x ≤ log v.q ^ C) :
    (translateRep hf.finite).Geometric := by
  let χ := cycloPow ℚ p d
  let g (x) := χ x * f x
  have hg : FrobeniusFunction g := by
    refine hf.twist χ ?_
    rw [show ⇑χ = (tateLine ℚ p d).char from funext fun x => (char_line χ x).symm]
    have e := geometric_tateLine (F := ℚ) (p := p) d
    exact .of_char e.isContinuous e.finitelyRamified
  have heq : ∀ᶠ v : FinPlace ℚ in cofinite,
      g v.aFrob = (v.q : QpBar p)^d * f v.aFrob := by
    filter_upwards [FinPlace.tendsto_q_cofinite.eventually (eventually_gt_atTop p)]
      with v hv
    rw [v.q_rat] at hv
    unfold g χ cycloPow
    rw [v.cycloPowOver_aFrob hv.ne', zpow_natCast]
  have poly : LT.PolyHeight g := by
    let j : E →ₐ[ℚ] AlgClosure ℚ := IsAlgClosed.lift
    obtain ⟨I, hI⟩ := lift i j
    refine ⟨I, j.fieldRange, j.equivFieldRange.toLinearEquiv.finiteDimensional, C, ?_⟩
    filter_upwards [hh, heq] with v hv he
    rw [he]
    obtain ⟨x, hx⟩ := hv.1
    exact ⟨⟨_, ⟨x, rfl⟩, hx.symm.trans (hI x).symm⟩, hv.2.2⟩
  have geo := Height.geometric hg poly (by
    filter_upwards [hh, heq] with v hv he
    rw [he]
    exact hv.2.1)
  exact (geometric_tate_iff d).mp ((translateRep_twist hf.finite χ).geometric_iff.mpr geo)

theorem capture : Capture := by
  rintro p hp f hf ⟨d, E, hE, B, C, hh⟩
  obtain ⟨C', h⟩ := normalize B C d (by positivity)
  let : NumberField E := @NumberField.mk E _ _ hE
  apply capture_of_height hf E.val.toRingHom d C'
  filter_upwards [hh, log_large.eventually h] with v hv hv'
  refine ⟨⟨⟨_, hv.1⟩, rfl⟩, hv.2.1, ?_⟩
  have hq : IsAlgebraic ℚ ((v.q : QpBar p)^d) :=
    ((isIntegral_natCast (R := ℚ) _).pow d).isAlgebraic
  have hf : IsAlgebraic ℚ (f v.aFrob) := by
    have : (v.q : QpBar p)^d ≠ 0 := pow_ne_zero _ (by
      rw [v.q_rat]; exact_mod_cast v.p.property.ne_zero)
    rw [← inv_mul_cancel_left₀ this (f v.aFrob)]
    exact hq.inv.mul hv.2.1.tower_top.isAlgebraic
  apply (weilHeight_mul_le hq hf).trans
  rw [weilHeight_pow, weilHeight_natCast]
  exact (add_le_add le_rfl hv.2.2).trans hv'

open _root_.NumberField

variable {K : Type} [Group K] [TopologicalSpace K]
    {τ : URep K} {d : ℕ} {good : Nat.Primes → Prop} {h : Nat.Primes → K}

theorem PackMelody.recorded [PNT.FrobeniusDensity]
    {H : HeightPack τ d good h} (m : PackMelody H) :
    Recorded τ h := by
  intro p hp ι
  have := H.finiteDimensional
  let : NumberField H.E := .mk
  let i : H.E →+* QpBar p :=
    ι.symm.toRingHom.comp ((algebraMap ℝ ℂ).comp (algebraMap H.E ℝ))
  obtain ⟨f, hf⟩ := m.2.coda i
  have cf : FrobeniusFunction f := by
    refine .of_invariant hf.continuous hf.cyclic ?_
      (hf.inertia.mono fun v hv g hg x => hv x g hg)
    obtain ⟨r, hr⟩ := hf.rank
    exact Module.rank_lt_aleph0_iff.mp (hr.trans_lt (Cardinal.natCast_lt_aleph0))
  have many : ∀ᶠ v : FinPlace ℚ in cofinite, good v.p :=
    FinPlace.ratEquiv.injective.tendsto_cofinite.eventually m.1
  suffices h : (translateRep cf.finite).Geometric by
    refine ⟨f, cf, h, ?_⟩
    filter_upwards [many, hf.powers] with v hv ht n
    rw [ht]
    change _ = ι (ι.symm ((H.t v.p n : ℝ) : ℂ))
    rw [H.t_eq hv, zpow_natCast, ι.apply_symm_apply]
  obtain ⟨C, hC⟩ := normalize H.B 1.01 0 le_rfl
  apply capture_of_height cf i d C
  filter_upwards [many, hf.powers, log_large.eventually hC]
    with v hv ht hb
  let x : H.E := (v.p.val : H.E)^d * H.t v.p 1
  have e : i x = (v.q : QpBar p)^d * f v.aFrob := by
    simp [x, v.q_rat, show f v.aFrob = _ from (pow_one v.aFrob) ▸ ht 1]
  rw [← e]
  refine ⟨⟨_, rfl⟩, (H.trace_integral hv).map i.toIntAlgHom, ?_⟩
  rw [weilHeight_map]
  apply (weilHeight_le_house (H.trace_integral hv)).trans
  apply le_trans _ hb
  rw [zero_mul, zero_add, v.q_rat, log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
  have : 0 ≤ log v.p.val := log_nonneg (by exact_mod_cast v.p.property.one_le)
  exact max_le (one_le_exp (mul_nonneg H.B_pos.le (rpow_nonneg this _)))
    ((pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr fun σ => H.trace_le hv σ.toRatAlgHom)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
