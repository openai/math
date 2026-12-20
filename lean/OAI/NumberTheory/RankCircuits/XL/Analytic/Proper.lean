module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Refine
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Valuative consequences

A function integral everywhere is constant. And the horizontal
divisibility criterion (using geometric places) implies local
power-times-unit at any valuation ring trivial on the field of
definition.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

variable {x : X}

/-- No poles implies constant. -/
lemma constant [Weighted] (h : ∀ w, XPlace w → w x ≤ 1) :
    ∃ c, x = constX c := by
  let R := (integralClosure ℂ X).toSubring
  have : IsIntegrallyClosedIn R X :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure ℂ X) X)
  suffices hx : x ∈ R by
    obtain ⟨c,rfl⟩ := const_of_alg (show IsIntegral ℂ x from hx).isAlgebraic
    exact ⟨c,rfl⟩
  rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := R), Subring.mem_iInf]
  rintro ⟨v,hv⟩
  have hf : Flat ⊤ v.valuation :=
    fun c _ => (v.valuation_le_one_iff _).mpr (hv ((integralClosure ℂ X).algebraMap_mem c))
  obtain ⟨n,hn,hx⟩ := full_cover x
  have : NeZero n := ⟨hn.ne'⟩
  rw [← fiber_top] at hx
  obtain ⟨w,hw,h'⟩ := refine_XPlace (HasRoots.top n) hf
  exact v.mem_of_valuation_le_one x (h' x hx (h w hw))

lemma extend_valuation {L M : Type*} [Field L] [Field M] (v : ValuationSubring L)
    (f : L →+* M) :
    ∃ w : ValuationSubring M, ∀ x, f x ∈ w ↔ x ∈ v := by
  let g := f.comp (algebraMap v L)
  obtain ⟨w,h,hl⟩ := IsLocalRing.exists_factor_valuationRing g
  refine ⟨w, fun x => ⟨fun hx => ?_, fun hx => h ⟨x,hx⟩⟩⟩
  by_cases hn : x = 0
  · rw [hn]
    exact zero_mem _
  rcases v.mem_or_inv_mem x with h' | h'
  · exact h'
  let y : v := ⟨_,h'⟩
  have hu : IsUnit y := IsUnit.of_map (g.codRestrict w.toSubring h) y
    (IsUnit.of_mul_eq_one ⟨_,hx⟩ (Subtype.ext (show f x⁻¹ * f x = 1 from by
      rw [← map_mul, inv_mul_cancel₀ hn, map_one])))
  obtain ⟨z,hz⟩ := hu.exists_right_inv
  have e : x⁻¹ * z.val = 1 := congrArg Subtype.val hz
  have ex : x = z.val := by
    calc
      x = x * (x⁻¹ * z.val) := by rw [e, mul_one]
      _ = z.val := by rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  exact ex.symm ▸ z.prop

end FieldChart

lemma Horiz.unit_ne {L : Subfield X} {n} {x} (h : Horiz L n x)
    (w) (hw : XPlace w) : ∃ z ∈ L, z ≠ 0 ∧ w (x / z^n) = 1 := by
  obtain ⟨z,hz,he⟩ := h.unit w hw
  by_cases hn : n = 0
  · exact ⟨1,one_mem _,one_ne_zero,by simpa only [hn,pow_zero] using he⟩
  exact ⟨z,hz,fun e => zero_ne_one (by rwa [e,zero_pow hn,div_zero,map_zero] at he), he⟩

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic FieldChart

lemma Horiz.val_ring [Weighted] {N : ℕ} [NeZero N] {K} (hK : HasRoots K N)
    (v : ValuationSubring (fiber N K))
    (h : ∀ c : ℂ, ∀ hc : c ∈ K,
      (⟨constX c, constX_mem_fiber.mpr hc⟩ : fiber N K) ∈ v)
    {n} (f : fiber N K) (hf : Horiz (fiber N K) n f) :
    ∃ z : fiber N K, z ≠ 0 ∧ (f / z^n) ∈ v ∧ (f / z^n)⁻¹ ∈ v := by
  obtain ⟨v', he⟩ := extend_valuation v (fiber N K).subtype
  have hv : Flat K v'.valuation :=
    fun c hc => (v'.valuation_le_one_iff _).mpr ((he _).mpr (h c hc))
  obtain ⟨w,hw,h'⟩ := refine_XPlace hK hv
  have transport (x : fiber N K) (hx : w x.val = 1) : x ∈ v :=
    (he x).mp (v'.mem_of_valuation_le_one _ (h' _ x.prop hx.le))
  obtain ⟨z,hz,hn,e⟩ := hf.unit_ne w hw
  refine ⟨⟨z,hz⟩, fun h0 => hn (congrArg Subtype.val h0), transport _ e, transport _ ?_⟩
  change w (f.val / z^n)⁻¹ = _
  rw [map_inv₀, e, inv_one]

end OAI.NumberTheory.RankCircuits.XL.Analytic
