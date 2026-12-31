module
public import Mathlib.Analysis.Complex.Circle
public import OAI.NumberTheory.Langlands.PicardLoc
public import OAI.NumberTheory.Langlands.PlacesGalois
public import OAI.NumberTheory.Langlands.FundamentalCurve.SliceLaw
import OAI.NumberTheory.Langlands.FundamentalCurve.Picard.Forcing
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.LFuncPrimes
import OAI.NumberTheory.Langlands.ClosureHom.Abs
import OAI.NumberTheory.Langlands.Intrinsic
import OAI.NumberTheory.Langlands.AbsGal.Unique

/-!
# From twist moments to pointwise equality

See P2 §19. The unit-circle support upgrade and the local conjugacy
constraint. Fix one prolongation at each place (then vary at the end).
-/

noncomputable section
public section

open OAI.NumberTheory.Langlands
open Set
namespace OAI.NumberTheory.Langlands.Prolong

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v w : FinPlace F}

variable (P : Prolong K ι v) (Q : Prolong K ι w)

private def adv : AbsoluteValue (AlgClosure F) ℝ where
  toFun x := ‖P.loc.bar x‖
  map_mul' _ _ := by rw [map_mul, norm_mul]
  nonneg' _ := norm_nonneg _
  eq_zero' _ := by rw [norm_eq_zero, map_eq_zero]
  add_le' _ _ := by rw [map_add]; exact norm_add_le ..

private theorem adv_base (x) : adv P (algebraMap F _ x) = v.toPlace.abv x := by
  change ‖P.loc.bar _‖ = _
  rw [P.loc.commutes, P.loc_base, norm_algebraMap, norm_one, mul_one, Place.norm_algebraMap]

private theorem adv_stable (z : P.D) :
    ∀ x, adv P (ZF.gal K ι z x) = adv P x :=
  (P.loc.mem_range_galMap_iff_norm P.denseRange_loc _).mp ⟨_, P.galMap_toGal z⟩

private theorem adv_compare [StabProjection K]
    (z : P.D) (hz : P.time z ≠ 1) (y : Q.D)
    (σ : AbsGal F) (h : σ * ZF.gal K ι z * σ⁻¹ = ZF.gal K ι y) :
    v = w ∧ ∀ x, adv Q (σ x) = adv P x := by
  let a := (adv Q).comp σ.toAlgHom.toRingHom.injective
  have ha (x) : a (algebraMap F _ x) = w.toPlace.abv x := by
    change adv Q (σ _) = _
    rw [σ.commutes, adv_base]
  have hs x : a (ZF.gal K ι z x) = a x := by
    change adv Q (σ _) = adv Q (σ x)
    rw [← AlgEquiv.mul_apply, mul_inv_eq_iff_eq_mul.mp h, AlgEquiv.mul_apply, adv_stable]
  have e : a = adv P := AbsGal.abv_unique (P.gal_ne_one z.property hz)
    ha (adv_base P) hs (adv_stable P z)
  constructor
  · exact Place.finite.inj (Place.ext (fun x => by rw [← ha, e, adv_base]))
  · intro x; exact congrArg (fun t : AbsoluteValue _ ℝ => t x) e

theorem gal_isConj (z : P.D) :
    IsConj (ZF.gal K ι z) (v.loc.galMap (P.toGal z)) := by
  obtain ⟨σ,h⟩ := P.loc.exists_auto v.loc (by simp [FinPlace.loc])
  exact isConj_iff.mpr ⟨σ⁻¹, by
    rw [← h, ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply,
      galMap_toGal, inv_inv]⟩

variable [StabProjection K]

private theorem locClass_conj
    (z y : P.D) (σ : AbsGal v.Comp)
    (h : P.loc.galMap σ * ZF.gal K ι z * (P.loc.galMap σ)⁻¹ = ZF.gal K ι y) :
    P.locClass z = P.locClass y := by
  let f := (LocalWeil.classArith _).comp P.toWeil
  let S := P.time ⁻¹' {P.time z} ∩ f ⁻¹' {f z}
  have hc : IsCompact S :=
    (P.time_isProperMap.isCompact_preimage isCompact_singleton).inter_right
      (isClosed_singleton.preimage f.continuous)
  let A := (ZF.gal K ι).comp P.D.subtypeₜ
  have hm : A y ∈ A '' S := by
    change ZF.gal K ι y ∈ _
    rw [← h]
    refine P.denseRange_toGal.induction_on σ
      ((hc.image A.continuous).isClosed.preimage (by fun_prop)) ?_
    intro t
    rw [P.galMap_toGal]
    refine ⟨t * z * t⁻¹, ⟨?_, ?_⟩, ?_⟩
    · change P.time _ = _; rw [map_mul, map_mul, map_inv, mul_comm _ (P.time z), mul_inv_cancel_right]
    · change f _ = _; rw [map_mul, map_mul, map_inv, mul_comm _ (f z), mul_inv_cancel_right]
    · change A _ = A t * A z * (A t)⁻¹; rw [map_mul, map_mul, map_inv]
  obtain ⟨y',⟨-,hy⟩,e⟩ := hm
  have hw : P.toWeil y' = P.toWeil y := (P.toWeil_eq_iff ..).mpr (by
    rw [P.toGalois_toWeil, P.galMap_toGal]; exact e)
  rw [locClass_apply, locClass_apply, ← hw]
  congr 1
  exact (show f y' = f z from hy).symm

/-- Conjugacy forcing, for a fixed choice of prolongations. -/
theorem locClass_eq_of_isConj
    (R : ∀ v : FinPlace F, Prolong K ι v) (z : (R v).D) (hz : (R v).time z ≠ 1)
    (y : (R w).D) (h : IsConj (ZF.gal K ι z) (ZF.gal K ι y)) :
    (R v).locClass z = (R w).locClass y := by
  obtain ⟨σ,h⟩ := isConj_iff.mp h
  obtain ⟨rfl,e⟩ := adv_compare _ _ z hz y σ h
  obtain ⟨τ,rfl⟩ :=
    ((R v).loc.mem_range_galMap_iff_norm (R v).denseRange_loc σ).mpr e
  exact locClass_conj (R v) z y τ h

end OAI.NumberTheory.Langlands.Prolong

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard
open _root_.MeasureTheory

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  (P : ∀ v : FinPlace F, Prolong K ι v)
  [StabProjection K]
  (η : IdeleClass F →ₜ* Circle) (l : ZF K ι →ₜ* Circle)
  [SliceNorm K]

private def momentOne (r : FinPlace F × ℕ+) (g : (P r.1).D →ₜ* Circle) :
    C(AbsGal F,ℂ) →L[ℂ] ℂ :=
  let μ := (P r.1).primeSlice r.2
  let f (h : C(AbsGal F,ℂ)) (z : (P r.1).D) := h (ZF.gal K ι z) * (g z : ℂ)
  have hle h z : ‖f h z‖ ≤ ‖h‖ := by
    simpa [f] using h.norm_coe_le_norm (ZF.gal K ι z)
  have hi h : Integrable (f h) μ := by
    have hc : Continuous (f h) := by unfold f; fun_prop
    exact Integrable.of_bound hc.aestronglyMeasurable _ (Filter.Eventually.of_forall (hle h))
  let L : C(AbsGal F,ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun h => ∫ z, f h z ∂μ
      map_add' := by
        intro h h'
        rw [← integral_add (hi h) (hi h')]
        simp [f, add_mul]
      map_smul' := by
        intro c h
        change _ = c • _
        rw [← integral_smul]
        simp [f, mul_assoc] }
  L.mkContinuous 1 (by
    intro h; rw [one_mul]
    change ‖∫ z, f h z ∂μ‖ ≤ ‖h‖
    simpa [μ] using norm_integral_le_of_norm_le_const (μ := μ)
      (Filter.Eventually.of_forall (hle h)))

def momentLocal (m : Nat.Primes × ℕ+) : C(AbsGal F,ℂ) →L[ℂ] ℂ :=
  ∑ r ∈ powersOver F m, (r.1.resDeg : ℂ) •
    momentOne P r (η.comp (P r.1).locClass)

def momentWave (m : Nat.Primes × ℕ+) : C(AbsGal F,ℂ) →L[ℂ] ℂ :=
  ∑ r ∈ powersOver F m, (r.1.resDeg : ℂ) •
    momentOne P r (l.comp (P r.1).D.subtypeₜ)

theorem momentLocal_apply (m) (h : C(AbsGal F,ℂ)) :
    momentLocal P η m h =
      rationalCoeffs (fun r =>
        ∫ z, h (ZF.gal K ι z.1) * (η ((P r.1).locClass z) : ℂ) ∂((P r.1).primeSlice r.2)) m := by
  rw [momentLocal, sum_apply]; rfl

omit [StabProjection K] in
theorem momentWave_apply (m) (h : C(AbsGal F,ℂ)) :
    momentWave P l m h =
      rationalCoeffs (sliceCoeff P (fun z => h (ZF.gal K ι z) * (l z : ℂ))) m := by
  rw [momentWave, sum_apply]; rfl

private theorem loc_one
    (mom : ∀ m (h : C(AbsGal F,ℂ)), (∀ a b, h (a*b*a⁻¹) = h b) →
      momentLocal P η m h = momentWave P l m h)
    (v : FinPlace F) (z : (P v).D) (j : ℕ+)
    (hz : ((P v).time z).toAdd = primeTimeK (v,j)) :
    l z.val = η ((P v).locClass z) := by
  let m := primeBelow (v,j)
  apply Subtype.ext; symm
  refine force_local (s := powersOver F m)
    (K := fun r => {x : (P r.1).D | ((P r.1).time x).toAdd = primeTimeK r})
    (w := fun r => r.1.resDeg) (P := fun _ x => ZF.gal K ι x.val)
    (f := fun r x => η ((P r.1).locClass x)) (g := fun r x => l x.val)
    (μ := fun r => (P r.1).primeSlice r.2)
    (fun _ _ => by infer_instance) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (v,j)
    (by simp [m]) z (by rw [Prolong.support_primeSlice]; exact hz)
  · intro r _; exact_mod_cast r.1.resDeg_pos
  · intro r _; fun_prop
  · intro r _; fun_prop
  · intro r _; fun_prop
  · intro r _
    exact (P r.1).time_isProperMap.isCompact_preimage
      (isCompact_singleton (x := Multiplicative.ofAdd (primeTimeK r)))
  · intro r _; exact (P r.1).ae_tau_primeSlice r.2
  · intros; simp
  · intros; simp
  · intro i _ x hx i' _ y _ h
    have ht : (P i.1).time x ≠ 1 :=
      fun e => (primeTimeK_pos i).ne (by
        rw [← show ((P i.1).time x).toAdd = _ from hx,e]; rfl)
    rw [Prolong.locClass_eq_of_isConj P x ht y h]
  · intro h hc
    specialize mom m h hc
    rw [momentLocal_apply, momentWave_apply] at mom
    push_cast; exact mom

private theorem loc_any
    (mom : ∀ m (h : C(AbsGal F,ℂ)), (∀ a b, h (a*b*a⁻¹) = h b) →
      momentLocal P η m h = momentWave P l m h)
    (v : FinPlace F) (z : (P v).D) :
    l z.val = η ((P v).locClass z) := by
  obtain ⟨n,hn⟩ : ((P v).time z).toAdd ∈ AddSubgroup.zmultiples v.logNorm :=
    ((P v).times _).mpr ⟨z.val,z.property,rfl⟩
  let j : ℕ+ := ⟨(-n).toNat + 1, by omega⟩
  have hj : 0 < n + j.val := by unfold j; dsimp; omega
  have t : primeTimeK (v,j) ∈ AddSubgroup.zmultiples v.logNorm :=
    ⟨j.val, by simp [primeTimeK, zsmul_eq_mul]⟩
  obtain ⟨x,hx,he⟩ := ((P v).times _).mp t
  let y : (P v).D := ⟨x,hx⟩
  have e : ((P v).time y).toAdd = primeTimeK (v,j) := he
  apply mul_right_cancel (b := l y.val)
  rw [← map_mul]
  conv_rhs => rw [loc_one P η l mom v y j e, ← map_mul, ← map_mul]
  refine loc_one P η l mom v (z*y) ⟨(n+j.val).toNat, by omega⟩ ?_
  rw [map_mul, toAdd_mul, e, ← hn]
  simp only [primeTimeK, zsmul_eq_mul]
  rw [← add_mul]
  congr 1
  change _ = ((n + j.val).toNat : ℝ)
  exact_mod_cast (Int.toNat_of_nonneg hj.le).symm

theorem realizes_of_moments
    (mom : ∀ (P : ∀ v : FinPlace F, Prolong K ι v) m (h : C(AbsGal F,ℂ)),
      (∀ a b, h (a*b*a⁻¹) = h b) →
      momentLocal P η m h = momentWave P l m h) :
    PicardRealizes η l := by
  classical
  intro v Q
  let P := Function.update (fun u : FinPlace F =>
    (Classical.ofNonempty : Prolong K ι u)) v Q
  rw [← show P v = Q from Function.update_self ..]
  exact loc_any P η l (mom P) v

end OAI.NumberTheory.Langlands.FundamentalCurve.Picard
