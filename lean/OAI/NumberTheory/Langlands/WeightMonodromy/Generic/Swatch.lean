module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Vivid
public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Gauge
import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Lights

/-!
# Polarity wrapper core

Use a cyclotomic twist. The Hit mask has already been applied.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open Langlands

open _root_.Filter

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
open _root_.NumberField

structure Swatch (q : Nat.Primes) (b : ℕ) (C : ℝ) (x : E) : Prop where
  integral : IsIntegral ℤ ((q.val : E)^b * x)
  small : house ((q.val : E)^b * x) ≤ (q.val : ℝ)^C
  large : AtLeast q x b → x = 0

lemma Swatch.zero (q : Nat.Primes) (b : ℕ) (C : ℝ) : Swatch q b C (0 : E) :=
  ⟨by rw [mul_zero]; exact isIntegral_zero,by rw [mul_zero,house,map_zero,norm_zero]; positivity,fun _ => rfl⟩

variable {K : Type} [NormedField K]
  {H : OpenSubgroup (AbsGal F)} {f : AbsGal F → K}
  {u : FinPlace E} (σ : u.Comp →+* K)

private theorem twist (hs : Isometry σ) (b : ℕ) (h : Vivid H f) :
    ∃ f', Vivid H f' ∧ (f' = 0 → f = 0) ∧ ∀ᶠ v in degreeOne F,
      f' v.aFrob = (v.p.val : K)^b * f v.aFrob := by
  let χ := σ.toMonoidHom.comp (light (F:=F) u.Comp b).toMonoidHom
  refine ⟨_,h.twist χ (hs.continuous.comp (light _ _).continuous) ?_,?_,?_⟩
  · filter_upwards [lamp_finite F u.Comp b] with v hv g hg
    have e := hv g hg
    change (algebraMap u.Comp (Module.End u.Comp (Unit → u.Comp))) (light _ _ _) = 1 at e
    rw [← map_one (algebraMap u.Comp _)] at e
    change σ (light _ _ _) = _
    erw [(algebraMap u.Comp (Module.End u.Comp (Unit → u.Comp))).injective e,map_one]
  · intro r
    funext g
    exact (mul_eq_zero.mp (congrFun r g)).resolve_left ((Group.isUnit g).map χ).ne_zero
  · have ne := (toPrimes F).eventually (show ∀ᶠ p in cofinite, p ≠ resChar u.Comp by
      simp [eventually_cofinite])
    filter_upwards [ne.degreeOne,eventually_degreeOne] with v hv eq
    change σ (light _ _ _) * _ = _
    rw [light_frob _ _ _ hv,eq,map_pow,map_natCast]

set_option backward.isDefEq.respectTransparency.types false in
theorem swatch [DeepAPI] (hs : Isometry σ)
    (d : Rich F) (h : Vivid H f) (hn : H.toSubgroup.Normal)
    (a : AbsGal F) {t : FinPlace F → E}
    {b : ℕ} {C : ℝ} (pos : 0 ≤ C)
    (ht : ∀ᶠ v in degreeOne F,
      σ (algebraMap E u.Comp (t v)) = f v.aFrob ∧
      Swatch v.p b C (t v) ∧ (¬Hit H a v.aFrob → t v = 0)) :
    DepthResult {v | Hit H a v.aFrob} t (f=0) := by
  have hits : ∃ᶠ v in powerSavingPlaces F, Hit H a v.aFrob :=
    d _ (H.isOpen.preimage (continuous_id.mul continuous_const))
      ⟨a, (show a * a⁻¹ ∈ H by simp)⟩
  have htp := powerSavingPlaces_le_degreeOne ht
  by_cases z : f = 0
  · have common : CommonDepth {v | Hit H a v.aFrob} t ⊤ := by
      filter_upwards [htp] with v hv _
      change t v = 0
      apply (σ.comp (algebraMap E u.Comp)).injective
      rw [map_zero,RingHom.comp_apply,hv.1,z]
      rfl
    exact ⟨_,common,fun _ h => h.unique common hits, iff_of_true rfl z⟩
  have freq : ∃ᶠ v in powerSavingPlaces F, f v.aFrob ≠ 0 := by
    obtain ⟨g,hg⟩ := Function.ne_iff.mp z
    refine (d _ (isOpen_ne_fun h.cont continuous_const) ⟨g,hg⟩).mono ?_
    rintro v ⟨x,hx⟩
    exact h.central _ _ ▸ hx
  suffices ∃ j : ℤ, CommonDepth {v | Hit H a v.aFrob} t j by
    obtain ⟨j,hj⟩ := this
    exact ⟨_,hj,fun _ h => h.unique hj hits,iff_of_false WithTop.coe_ne_top z⟩
  apply finite_depth (b:=b)
  · filter_upwards [htp] with v hv _
    rw [←zero_sub, ←atLeast_shift]
    intro w _
    rw [neg_zero,zpow_zero]
    exact integral_iff.mp hv.2.1.integral _
  · refine (freq.and_eventually htp).mono ?_
    rintro v ⟨hn,he,x,y⟩
    have ne : t v ≠ 0 := by intro e; apply hn; rw [←he,e,map_zero,map_zero]
    exact ⟨not_not.mp (mt y ne),mt x.large ne⟩
  obtain ⟨p,hp,hnp,eq⟩ := twist σ hs b h
  let y (v : FinPlace F) := (v.p.val : E)^b * t v
  have he : ∀ᶠ v in degreeOne F, σ (algebraMap E u.Comp (y v)) = p v.aFrob := by
    filter_upwards [ht,eq] with v hv ev
    simp [y,hv.1,ev]
  obtain ⟨R,γ,st,fr,nγ,real⟩ := hp.normalize d σ hs
    (he.mono fun _ hv => ⟨_,hv⟩) (mt hnp z)
  classical
  let c (v : FinPlace F) : 𝓞 E :=
    if h : IsIntegral ℤ (γ*y v) then ⟨γ*y v,h⟩ else 0
  have ec : ∀ᶠ v in degreeOne F, (c v : E) = γ*y v ∧
      algebraMap E u.Comp (c v : E) = R.coeff v.aFrob := by
    filter_upwards [he,ht] with v hv tv
    obtain ⟨e,i⟩ := real _ _ hv tv.2.1.integral
    simp only [c,dite_eq_left i]
    exact ⟨rfl,e⟩
  have paint : Paint R c H a := by
    refine ⟨hn,st,fr,⟨1+C,by positivity,?_⟩,?_⟩
    · have big := (tendsto_natCast_atTop_atTop.comp
        (FinPlace.tendsto_q_cofinite (F:=F))).eventually (eventually_ge_atTop (house γ))
      filter_upwards [ht,ec,big.degreeOne,eventually_degreeOne] with v tv cv bv dv
      refine ⟨cv.2,?_⟩
      rw [cv.1,Real.rpow_add (by exact_mod_cast v.q_pos),Real.rpow_one]
      refine (house_mul_le ..).trans (mul_le_mul bv ?_ (house_nonneg _) (by positivity))
      rw [dv]
      exact tv.2.1.small
    · filter_upwards [ht,ec] with v tv cv nh
      apply Subtype.ext
      change (c v : E) = 0
      rw [cv.1]
      simp [y,tv.2.2 nh]
  intro k posk
  obtain ⟨m,hm⟩ := DeepAPI.polarity paint posk
  refine ⟨m,?_⟩
  filter_upwards [hm,powerSavingPlaces_le_degreeOne ec,units nγ] with v hv cv u hit
  rw [← hv hit,←atLeast_shift]
  change AtLeast _ (y v) _ ↔ _
  rw [←u,←cv.1]
  exact (AtLeast.integral_div (c v).property k).symm

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
