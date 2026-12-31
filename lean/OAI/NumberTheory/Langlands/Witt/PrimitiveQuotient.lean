module

public import OAI.NumberTheory.Langlands.Witt.Primitive
import OAI.NumberTheory.Langlands.Witt.PrimitiveResidue
import OAI.NumberTheory.Langlands.Witt.Adic
import OAI.NumberTheory.Langlands.WittVector.Unit
import OAI.NumberTheory.Langlands.ValuationFraction

/-!
# The quotient by a primitive Witt vector

In the mixed characteristic case, prove the quotient is complete separated
p-adically, and construct its valuation by transferring divisibility
via Teichmüller. This gives existence of an untilt model with the expected norm.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Witt

open ArithmeticGeometry.Langlands

open _root_.WittVector WittVector

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)

variable {ξ : WittVector p (unitBall K)}

/-- Primitive expansion as Teichmüller plus p times a unit. -/
public lemma Primitive.expansion (hξ : Primitive ξ) :
    ∃ u : A, IsUnit u ∧ ξ = teichmuller p (ξ.coeff 0) + p * u := by
  obtain ⟨u,hu⟩ := p_dvd_sub ξ
  refine ⟨u, Primitive.isUnit_of_p_mul ?_, by rw [← hu, add_sub_cancel]⟩
  rw [← hu, primitive_iff_residue, map_sub, map_teichmuller,
    unitBall.residue_eq_zero.mpr hξ.1, teichmuller_zero, sub_zero]
  exact (primitive_iff_residue _).mp hξ

public lemma Primitive.associated_p (hξ : Primitive ξ) (h0 : ξ.coeff 0 = 0) :
    Associated (p : A) ξ := by
  obtain ⟨u, hu, e⟩ := hξ.expansion
  rw [h0, teichmuller_zero, zero_add] at e
  exact ⟨hu.unit, e.symm⟩

private lemma equal_characteristic [CompleteSpace K] (hξ : Primitive ξ)
    (h0 : ξ.coeff 0 = 0) : Nonempty (UntiltModel ξ) := by
  exact ⟨{ Carrier := K
           eval := constantCoeff
           surj := constantCoeff_surjective p
           ker := fun x =>
             (p_dvd x).symm.trans (hξ.associated_p h0).dvd_iff_dvd_left
           teich := fun x => congrArg norm (teichmuller_coeff_zero p x)
           norm_p := by rw [h0, CharP.cast_eq_zero, norm_zero, norm_zero] }⟩

namespace Primitive

variable {R : Type} [CommRing R]
variable (hξ : Primitive ξ)
variable (f : WittVector p (unitBall K) →+* R) (hf : Function.Surjective f)
variable (ker : ∀ x, f x = 0 ↔ ξ ∣ x)

private def t : unitBall K →*₀ R where
  toFun a := f (teichmuller p a)
  map_one' := by rw [map_one, map_one]
  map_mul' a b := by rw [map_mul, map_mul]
  map_zero' := by rw [teichmuller_zero, map_zero]

include hξ ker in
private lemma assoc : Associated (t f (ξ.coeff 0)) (p : R) := by
  obtain ⟨u, hu, e⟩ := hξ.expansion
  have eq := (ker ξ).mpr dvd_rfl
  rw [e, map_add, map_mul, map_natCast, add_eq_zero_iff_eq_neg, ← mul_neg] at eq
  exact (Associated.symm ⟨(hu.map f).neg.unit, eq.symm⟩)

omit [PerfectRing K p] in
include hf in
private lemma isUnit_one_add (a : unitBall K) (ha : ‖a‖ < 1) (x : R) :
    IsUnit (1 + t f a * x) := by
  obtain ⟨y, rfl⟩ := hf x
  change IsUnit (1 + f (teichmuller p a) * f y)
  rw [← map_mul, ← map_one f, ← map_add]
  apply IsUnit.map
  rw [isUnit_iff_coeff_zero]
  change IsUnit (constantCoeff (1 + teichmuller p a * y))
  rw [map_add, map_one, map_mul,
    show constantCoeff (teichmuller p a) = a from teichmuller_coeff_zero p a,
    unitBall.isUnit_iff]
  apply (unitBall.norm_le_one _).antisymm
  by_contra! h
  rw [← unitBall.residue_eq_zero, map_add, map_one, map_mul, unitBall.residue_eq_zero.mpr ha,
    zero_mul, add_zero] at h
  exact one_ne_zero h

omit [CharP K p] [PerfectRing K p] in
include hξ hf ker in
private lemma norm_of_isUnit (a : unitBall K) (h : IsUnit (t f a)) : ‖a‖ = 1 := by
  obtain ⟨b,e⟩ := (show t f a ∣ 1 from h.dvd)
  obtain ⟨x, rfl⟩ := hf b
  change 1 = f (teichmuller p a) * _ at e
  rw [← map_one f, ← map_mul, ← sub_eq_zero, ← map_sub, ker] at e
  obtain ⟨y, e⟩ := e
  replace e := congrArg constantCoeff e
  rw [map_sub, map_one, map_mul, map_mul,
    show constantCoeff (teichmuller p a) = a from teichmuller_coeff_zero p a] at e
  replace e := congrArg (unitBall.residue K) e
  apply (unitBall.norm_le_one _).antisymm
  by_contra! ha
  rw [map_sub, map_one, map_mul, map_mul,
    show unitBall.residue K (constantCoeff ξ) = 0 from unitBall.residue_eq_zero.mpr hξ.1,
    unitBall.residue_eq_zero.mpr ha, zero_mul, zero_mul, sub_zero] at e
  exact one_ne_zero e

include hξ hf ker

private lemma assoc_not_dvd (x : R) (hx : ¬ (p : R) ∣ x) :
    ∃ a, Associated (t f a) x := by
  obtain ⟨w, rfl⟩ := hf x
  let a := w.coeff 0
  have hp := assoc hξ f ker
  have hd : t f (ξ.coeff 0) ∣ f w - t f a := hp.dvd.trans (p_dvd_sub_map f w)
  have ha : ‖ξ.coeff 0‖ < ‖a‖ := by
    by_contra! h
    have := dvd_add hd (map_dvd (t f) (unitBall.dvd_iff_norm_le.mpr h))
    rw [sub_add_cancel] at this
    exact hx (hp.symm.dvd.trans this)
  obtain ⟨c, hc⟩ := unitBall.dvd_iff_norm_le.mpr ha.le
  have hc' : ‖c‖ < 1 := by
    rw [hc, norm_mul] at ha
    by_contra! h
    exact ha.not_ge (le_mul_of_one_le_right (norm_nonneg _) h)
  rw [hc, map_mul] at hd
  obtain ⟨z,hz⟩ := hd
  refine ⟨a, (isUnit_one_add f hf c hc' z).unit, ?_⟩
  change t f a * (1 + t f c * z) = _
  rw [mul_add, mul_one, ← mul_assoc, ← hz, add_sub_cancel]

private lemma assoc_exists [IsHausdorff (Ideal.span {(p : R)}) R] (x : R) :
    ∃ a, Associated (t f a) x := by
  by_cases hx : x = 0
  · exact ⟨0, by rw [hx, map_zero]⟩
  obtain ⟨n,y,rfl,hy⟩ := Adic.exists_pow_mul_not_dvd (p : R) x hx
  obtain ⟨a, ha⟩ := assoc_not_dvd hξ f hf ker y hy
  exact ⟨ξ.coeff 0 ^ n * a, by
    rw [map_mul, map_pow]
    exact (assoc hξ f ker).pow_pow.mul_mul ha⟩

omit hf in
private lemma regular_t (hp : IsRegular (p : R)) (a : unitBall K) (ha : a ≠ 0) :
    IsRegular (t f a) := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr ha) hξ.1
  rw [← norm_pow] at hn
  have hd := map_dvd (t f) (unitBall.dvd_iff_norm_le.mpr hn.le)
  rw [map_pow] at hd
  obtain ⟨z,hz⟩ := hd.trans (assoc hξ f ker).pow_pow.dvd
  have hr := hp.pow n
  rw [hz, mul_comm] at hr
  rw [Commute.isRegular_iff (fun _ => mul_comm ..)]
  exact IsLeftRegular.of_mul hr.left

private lemma mixed_characteristic (h0 : ξ.coeff 0 ≠ 0) :
    Nonempty (UntiltModel ξ) := by
  have hpair := regularPair (IsRegular.of_ne_zero h0)
  have hp := hpair.regular_quotient f hf ker
  rw [map_natCast] at hp
  have hc := hpair.complete_quotient f hf ker
  rw [map_natCast] at hc
  obtain ⟨v, hv, hv'⟩ := ValuationFraction.exists_valuation (t f)
    (ValuationFraction.dvd_iff (t f) (regular_t hξ f ker hp)
      (norm_of_isUnit hξ f hf ker))
    (assoc_exists hξ f hf ker)
  have hvp := hv' _ _ (assoc hξ f ker)
  have hv0 : 0 < (v p : ℝ) := by rw [hvp]; exact norm_pos_iff.mpr h0
  have hv1 : (v p : ℝ) < 1 := hvp.trans_lt hξ.1
  obtain ⟨@⟨K', field, ultra, comp, e, he⟩⟩ := ValuationFraction.exists_model v hv p hv0 hv1
  refine ⟨{ Carrier := K'
            eval := e.toRingHom.comp f
            surj := e.surjective.comp hf
            ker := fun x => ?_
            teich := fun a => (he (t f a)).trans (hv' _ _ (Associated.refl _))
            norm_p := ?_ }⟩
  · change e (f x) = 0 ↔ _
    rw [← map_zero e, e.injective.eq_iff, ker]
  · change ‖(p : unitBall K')‖ = _
    rw [← map_natCast e, he, hvp]

end Primitive

public theorem Primitive.exists_model [CompleteSpace K] (hξ : Primitive ξ) :
    Nonempty (UntiltModel ξ) := by
  by_cases h0 : ξ.coeff 0 = 0
  · exact equal_characteristic hξ h0
  · exact mixed_characteristic hξ (Ideal.Quotient.mk (Ideal.span {ξ}))
      Ideal.Quotient.mk_surjective
      (fun _ => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton) h0

attribute [local instance] UntiltModel.field UntiltModel.ultra

public lemma UntiltModel.exists_associated (M : UntiltModel ξ) (hξ : Primitive ξ)
    (x : unitBall M.Carrier) :
    ∃ a, Associated (M.eval (teichmuller p a)) x := by
  have : IsHausdorff (Ideal.span {(p : unitBall M.Carrier)}) (unitBall M.Carrier) := by
    rw [Adic.isHausdorff_iff_dvd]
    intro y hy
    by_contra h
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr h)
      (show ‖(p : unitBall M.Carrier)‖ < 1 from M.norm_p.trans_lt hξ.1)
    rw [← norm_pow] at hn
    exact hn.not_ge (unitBall.dvd_iff_norm_le.mp (hy n))
  exact Primitive.assoc_exists hξ M.eval M.surj M.ker x

end OAI.NumberTheory.Langlands.Witt
