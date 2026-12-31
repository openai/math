module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction.HeightOps
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.ArithmeticTheorem.Arithmetic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Effectivity
import OAI.NumberTheory.Langlands.WDSize
import OAI.NumberTheory.Langlands.FRep.ScalarBasic
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.GlobalBasic

/-!
# Arithmetic bound gives the height and denominator conditions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction

open ArithmeticGeometry.Langlands

open _root_.Filter

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {p : ℕ} [Fact p.Prime]

open Real _root_.NumberField WeilHeightFacts

variable [WeilHeightFacts]

private theorem arch {t : K} {v : FinPlace F} {C β : ℝ} (i : IsIntegral ℤ t)
    (a : AllNormLe t (C * (v.q : ℝ)^β)) :
    weilHeight t ≤ (log (max 1 C) / log 2 + max 0 β) * log v.q := by
  have p := q2 v
  have q : (1:ℝ) ≤ v.q := by linarith
  have c : 1 ≤ max 1 C := le_max_left _ _
  apply (weilHeight_le_house i).trans
  have bound : house t ≤ C * (v.q : ℝ)^β := by
    rw [house_eq_sup']
    let r : NNReal := ⟨_, a.nonneg⟩
    change (Finset.univ.sup' _ _ : NNReal) ≤ r
    exact Finset.sup'_le _ _ fun σ _ => (a.map σ).norm_le
  calc
    _ ≤ log (max 1 C * (v.q : ℝ)^(max 0 β)) := by
      refine log_le_log (by positivity) (max_le ?_ (bound.trans ?_))
      · exact one_le_mul_of_one_le_of_one_le c (one_le_rpow q (le_max_left _ _))
      · exact mul_le_mul (le_max_right _ _) (rpow_le_rpow_of_exponent_le q (le_max_right _ _))
          (by positivity) (by positivity)
    _ ≤ _ := by
      rw [log_mul (by positivity) (by positivity), log_rpow (by positivity), add_mul]
      gcongr
      exact absorb (log_nonneg c) v

theorem bound_height {f : FinPlace F → QpBar p} {l}
    (ι : AlgClosure ℚ →+* QpBar p) (E : IntermediateField ℚ (AlgClosure ℚ))
    (he : FiniteDimensional ℚ E) (m : ℕ) (hm : 0 < m) (C β : ℝ)
    (h : ∀ᶠ v in l, ∃ t ∈ E, f v = ι t ∧ IsIntegral ℤ (m * t) ∧ AllNormLe t (C * (v.q : ℝ) ^ β)) :
    HeightCondition f l ∧ BoundedDen f l := by
  have : NumberField E := ⟨⟩
  have s : HeightCondition (fun v => m * f v) l := by
    refine ⟨_,(E.equivMap ι.toRatAlgHom).toLinearEquiv.finiteDimensional,
      log (max 1 (m * C)) / log 2 + max 0 β,?_⟩
    filter_upwards [h] with v hv
    obtain ⟨t,ht,e,i,a⟩ := hv
    let x : E := ⟨_, E.mul_mem (E.natCast_mem m) ht⟩
    rw [e,← map_natCast ι m,← map_mul]
    refine ⟨⟨x.val,x.property,rfl⟩,?_⟩
    rw [weilHeight_map, show (m : AlgClosure ℚ) * t = E.val.toRingHom x from rfl,weilHeight_map]
    refine arch ((isIntegral_algHom_iff (E.val.restrictScalars ℤ) (by exact E.val.injective)).mp i)
      ((allNormLe_map_iff E.val).mp ?_)
    rw [mul_assoc]
    exact (hasAllNorm_natCast m).le.mul a
  constructor
  · have alg : IsAlgebraic ℚ ((m : QpBar p)⁻¹) := (isAlgebraic_natCast _).inv
    simpa [← mul_assoc,hm.ne'] using hc_mul (hc_const alg) s
  · refine ⟨m,hm,?_⟩
    filter_upwards [h] with v hv
    obtain ⟨t,-,e,i,-⟩ := hv
    rw [e,← map_natCast ι m,← map_mul]
    exact i.map ι.toIntAlgHom

theorem arithmetic [PeriodRings] [EffectivityTheorem] : ArithmeticTheorem where
  bound ok ι E he m hm C β h :=
    let ⟨height,den⟩ := bound_height ι E he m hm C β h
    ⟨EffectivityTheorem.geometric ok height,EffectivityTheorem.effective ok height den⟩

theorem rational_eff [PeriodRings] [EffectivityTheorem]
    (base : ∀ (p : ℕ) [Fact p.Prime] (X : FRep ℚ_[p] (AbsGal ℚ)), X.Semisimple →
      (X.baseChange (QpBar p)).Semisimple) :
    RationalEffectivity := by
  intro p _ X c f s h d
  have ok : (X.baseChange (QpBar p)).TraceOK :=
    ⟨c.baseChange (isometry_algebraMap _ _).continuous,
      (FRep.finitelyRamified_baseChange_iff _).mpr f, base p X s⟩
  let i := algebraMap ℚ_[p] (QpBar p)
  have eq : (X.baseChange (QpBar p)).aFrobTrace = fun v => i (X.aFrobTrace v) :=
    funext fun v => X.char_baseChange _ _
  have hm := (hc_map i h).mono primeDensityPlaces_le_cofinite
  rw [← eq] at hm
  refine ⟨EffectivityTheorem.geometric ok hm,EffectivityTheorem.effective ok hm ?_⟩
  rw [eq]
  refine ⟨1,by decide,primeDensityPlaces_le_cofinite ?_⟩
  filter_upwards [d] with v hv
  rw [Nat.cast_one,one_mul]
  exact hv.map i.toIntAlgHom

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction
