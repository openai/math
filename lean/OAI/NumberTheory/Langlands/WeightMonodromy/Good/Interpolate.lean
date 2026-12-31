module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Good.Recovery
public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.API
public import OAI.ArithmeticGeometry.Langlands.WeilHeightFacts.WeilHeightAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Good.Band
import OAI.NumberTheory.Langlands.TraceSample
import OAI.NumberTheory.Langlands.SameRoots

/-!
# First-trace controls from arithmetic interpolation
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Good

open ArithmeticGeometry.Langlands

open _root_.Filter

section

open WeilHeightFacts _root_.NumberField Real IntermediateField

variable [WeilHeightFacts]

private theorem bound_integral {k : Type} [Field k] [CharZero k] {x : k} {H : ℝ}
    (hH : 0 ≤ H) (b : AllNormLe x (exp H)) (hi : IsIntegral ℤ x) :
    weilHeight x ≤ H := by
  let E := ℚ⟮x⟯
  have : FiniteDimensional ℚ E := adjoin.finiteDimensional b.1.isIntegral
  have : NumberField E := ⟨⟩
  let y : E := ⟨x,mem_adjoin_simple_self ℚ x⟩
  let f := E.val.toRingHom
  have yi : IsIntegral ℤ y := (isIntegral_algHom_iff f.toIntAlgHom f.injective).mp hi
  have yb : AllNormLe y (exp H) := (allNormLe_map_iff f).mp b
  have : house y ≤ exp H :=
    (pi_norm_le_iff_of_nonneg (exp_pos H).le).mpr (allNormLe_iff.mp yb)
  change weilHeight (f y) ≤ _
  rw [weilHeight_map]
  refine (weilHeight_le_house yi).trans ?_
  exact (log_le_iff_le_exp (by positivity)).mpr (max_le (one_le_exp hH) this)

/-- Elementary height estimate if house and denominator ≤ exp H. -/
private theorem bound {k : Type} [Field k] [CharZero k] {x : k} {H : ℝ} (hH : 0 ≤ H)
    (b : AllNormLe x (exp H))
    (d : ℕ) (hd : 0 < d) (hb : d ≤ exp H) (hi : IsIntegral ℤ (d * x)) :
    weilHeight x ≤ 3 * H := by
  have nat := (hasAllNorm_natCast (k := k) d).le
  have b' := (nat.mono hb).mul b
  rw [←exp_add] at b'
  calc
    weilHeight x = weilHeight ((d*x)/d) := by
      rw [mul_div_cancel_left₀ _ (by exact_mod_cast hd.ne' : (d:k) ≠ 0)]
    _ ≤ _ := weilHeight_div_le b'.1 nat.1
    _ ≤ (H+H) + H := add_le_add (bound_integral (by positivity) b' hi)
      (by rw [weilHeight_natCast]; exact (log_le_iff_le_exp (by positivity)).mpr hb)
    _ = 3 * H := by ring

end

private theorem descend {k : Type} [Field k] [CharZero k]
    {E : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (f : E →ₐ[ℚ] k) (ι : AlgClosure ℚ →+* k) :
    ∃ D : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ D ∧
      ∀ x, ∃ y ∈ D, f x = ι y := by
  let g := ι.toRatAlgHom
  let h := f.codRestrict g.fieldRange.toSubalgebra fun x =>
    (range_emb_iff ι _).mpr ((Algebra.IsAlgebraic.isAlgebraic x).algHom f)
  let j := g.equivFieldRange.symm.toAlgHom.comp h
  refine ⟨j.fieldRange, ?_, fun x => ⟨j x,⟨x,rfl⟩,?_⟩⟩
  · exact FiniteDimensional.of_surjective j.equivFieldRange.toLinearMap
      j.equivFieldRange.surjective
  · exact congrArg Subtype.val (g.equivFieldRange.apply_symm_apply (h x)).symm

private theorem absorb (C : ℝ) (hC : 0 < C) (m : ℕ) :
    ∀ᶠ v : FinPlace ℚ in cofinite,
      3 * (C * (1 + Real.log v.q)^m) ≤ Real.log v.q ^ ((m:ℝ)+1) := by
  have h := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (FinPlace.tendsto_q_cofinite (F := ℚ)))
  filter_upwards [h.eventually (eventually_ge_atTop 1),
    h.eventually (eventually_ge_atTop (3*C*2^m))] with v hv hv'
  change 1 ≤ Real.log v.q at hv
  rw [Real.rpow_add_one (by linarith), Real.rpow_natCast]
  calc
    _ ≤ 3 * (C * (2 * Real.log v.q)^m) := by gcongr; linarith
    _ = Real.log v.q ^ m * (3*C*2^m) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hv' (pow_nonneg (by linarith) _)

variable [PeriodRings] {p : ℕ} [Fact p.Prime]

public theorem of_interpolate [WeilHeightFacts] (hi : Interp.Interpolate)
    (X : Interp.Input p) (ι : AlgClosure ℚ →+* QpBar p) : Control X.ρ.barRep ι := by
  have hs : ∀ᶠ v : FinPlace ℚ in cofinite,
      X.ρ.barRep.aFrobTrace v = algebraMap _ _ (X.s (FinPlace.ratEquiv v) 1) := by
    filter_upwards [FinPlace.ratEquiv.injective.tendsto_cofinite X.cofinite] with v hv
    rw [X.map_s hv, pow_one, Interp.fr, Equiv.symm_apply_apply]
    rfl
  obtain ⟨hfield,hden⟩ := hi p X
  constructor
  · obtain ⟨E,C,m,hE,hC,hfield⟩ := hfield
    let f := (algebraMap ℚ_[p] (QpBar p)).toRatAlgHom.comp E.val
    obtain ⟨D,hD,h⟩ := descend f ι
    refine ⟨D,hD,(m:ℝ)+1,?_⟩
    filter_upwards [hs,absorb C hC m] with v hv ha
    have b := hfield v.p
    have e : PNT.primes.L v.p = Real.log v.q := by rw [v.q_rat]; rfl
    rw [e] at b
    obtain ⟨x,hx,hσ,d,hd,hde,hint⟩ := b
    rw [hv,FinPlace.ratEquiv_apply,←hx]
    refine ⟨h x,le_trans (bound ?_ ?_ d hd hde ?_) ha⟩
    · have : 0 ≤ Real.log v.q := Real.log_nonneg (by exact_mod_cast v.one_lt_q.le)
      positivity
    · exact (allNormLe_iff.mpr fun σ => hσ σ.toRatAlgHom).map f
    · rw [hx,←map_natCast (algebraMap ℚ_[p] (QpBar p)),←map_mul]
      exact hint.map (algebraMap ℚ_[p] (QpBar p)).toIntAlgHom
  · obtain ⟨d,ε,hd,hε,h⟩ := hden
    have hm := band (fun q => IsIntegral ℤ (d * X.s q 1)) hε h
    refine ⟨d,hd,_,_,hm.inter_cofinite hs, fun v hv => ?_⟩
    rw [hv.2,←map_natCast (algebraMap ℚ_[p] (QpBar p)),←map_mul]
    have : IsIntegral ℤ (d * X.s v.p 1) := hv.1
    exact this.map (algebraMap ℚ_[p] (QpBar p)).toIntAlgHom

end OAI.NumberTheory.Langlands.WeightMonodromy.Good
