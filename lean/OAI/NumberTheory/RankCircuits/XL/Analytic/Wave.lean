module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Wind
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Proper

/-!
# The boundary

Light functions have no poles off the cusps. Therefore the coupled action
preserves cuspidality. Also reduce universal properties of Gauss places
over all translates to integral translates.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

open FieldChart OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable [Weighted] {x : X} {w : AbsoluteValue X ℝ}

namespace FieldChart

lemma Light.ride (hx : Light x) (a : CX) : Light (a • x) := by
  have := toward_ne (breath_dpos a)
  obtain ⟨g,hg⟩ := (beam_limit (breath_dpos a) (diagAct a.base x)).exists
  rw [companion_smul, ← hg]
  exact (hx.diagonal a.base).rat g

lemma Light.inside (hx : Light x) (hw : XPlace w) (hc : ¬ Cusp w) : w x ≤ 1 := by
  obtain ⟨N,hN,h⟩ := full_cover x
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨τ,γ,hγ⟩ := agree_spot N hw hc
  exact (hγ h).mpr ((hx.rat (sgQ γ)).spot_le τ)

lemma Light.inside_unit (hx : Light x) (hi : Light x⁻¹) (hn : x ≠ 0)
    (hw : XPlace w) (hc : ¬ Cusp w) : w x = 1 :=
  (hx.inside hw hc).antisymm ((inv_le_one₀ (w.pos hn)).mp (by
    rw [← map_inv₀]; exact hi.inside hw hc))

end FieldChart

lemma cusp_ride (hw : XPlace w) (a : CX) : Cusp (ride w a) ↔ Cusp w := by
  apply not_iff_not.mp
  constructor
  · intro h
    have hi := (jX_light.ride a⁻¹).inside (hw.ride a) h
    rw [ride_apply, smul_inv_smul] at hi
    exact not_lt.mpr hi
  · intro h
    exact not_lt.mpr ((jX_light.ride a).inside hw h)

lemma gauss_ride_integral {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v) (a : CX) :
    ∃ b : CX, b.ga ∈ Set.range ig ∧ b.base = a.base ∧
      ∀ y : X, gaussV v (a • y) = gaussV v (b • y) := by
  obtain ⟨g,hg,k,hk⟩ := factor_upper_ig a.ga
  refine ⟨(Duo.rat cyclC g)⁻¹ * a, ⟨k,?_⟩, by simp, fun y => ?_⟩
  · rw [Duo.mul_ga, Duo.inv_ga, Duo.rat_ga, ← hk, inv_mul_cancel_left]
  · rw [← gauss_rat hv hg ((_ * a) • y), mul_smul, smul_inv_smul]

lemma cusp_residue {K : Subfield ℂ} {N} [NeZero N]
    (hw : XPlace w) (hc : Cusp w) (hK : HasRoots K N)
    (hx : x ∈ fiber N K) (hle : w x ≤ 1) :
    ∃ c ∈ K, w (x - constX c) < 1 := by
  obtain ⟨γ,hγ⟩ := agree_cusp N hw hc
  refine ⟨_, mem_based.mp (sgAct_fiber hK hx γ).2 0,
    (hγ.lt (sub_mem hx.1 (constX_mem_full ..))).mpr ?_⟩
  rw [turn_apply, map_sub, sgAct, ratAct_const]
  exact far_sub_coeff ((hγ hx.1).mp hle)

end OAI.NumberTheory.RankCircuits.XL.Analytic
