module

public import OAI.NumberTheory.Transcendence.Geo.PD.ProbeClass
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Relative
import OAI.NumberTheory.Transcendence.Geo.PD.LocalProbe
import OAI.NumberTheory.Transcendence.Geo.Point.Limits

/-! # Gauge covariance of the Thom class

The Thom class of a smooth pair transforms under a (not necessarily
invertible) Betti gauge by the expected Tate power. This follows by

1. comparing `P¹` to `Gm`;
2. using this law on the product of projective lines,
   also with point support;
3. testing locally on the pair: there are maps to the
   product of projective lines pulling the origin back
   to the support.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Betti Cell

variable {K : Type} [Field K] {s : K →+* ℂ} [HBFinite]

namespace BaseGauge

variable (g : BaseGauge s)

open AlgebraicGeometry.SFT PlineH

lemma relative_Gm_toA1 (x) :
    g.relative (Gm.toA1 K) 2 x = g.chi • x := by
  obtain ⟨x,rfl⟩ := (boundary (Sp.pt s) ℂ).surjective x
  let h : (1 : ℤ)+1=2 := rfl
  change g.relative _ _ (δH ℂ _ h x) = _ • δH ℂ _ h x
  rw [relative_δ, ordinary_Gm, map_smul]

lemma relative_plineChart (x) :
    g.relative (plineChart K 1) 2 x = g.chi • x := by
  apply (excise (Sp.pt s) ℂ 2).injective
  rw [excise_apply, ← relative_pull _ (pline_overlap K).w, relative_Gm_toA1,
    map_smul, excise_apply]

lemma ordinary_pline (x) :
    g.ordinary (pline (Sp K)) 2 x = g.chi • x := by
  obtain ⟨x,rfl⟩ := (forgetSupport (Sp.pt s) ℂ).surjective x
  rw [forgetSupport_apply, ordinary_π, relative_plineChart, map_smul]

variable [Purity] [AnRegular]

attribute [local implicit_reducible] SFT.power
lemma ordinary_probeClass (a : ℕ) :
    g.ordinary (probe (Sp K) a) (2*a) (probeClass (Sp.pt s) ℂ a) =
      g.chi ^ a • probeClass (Sp.pt s) ℂ a := by
  induction a with
  | zero =>
    rw [probeClass_zero, pow_zero, one_smul]
    exact g.ordinary_const _ _
  | succ a ih =>
    rw [probeClass_succ]
    rw [ordinary_cup, ordinary_pull, ordinary_pull, ordinary_pline, ih, map_smul, map_smul,
      map_smul, LinearMap.smul_apply, map_smul, smul_smul, pow_succ']

lemma relative_theta_probe (a : ℕ) :
    let c := (thomPair_probeZero _ a).theta (Sp.pt s) ℂ
    g.relative _ _ c = g.chi ^ a • c := by
  apply probe_injective _ _ _
  rw [← ordinary_π, map_smul]
  exact g.ordinary_probeClass _

variable {D U X : SchFT K} {i : D ⟶ X} {j : U ⟶ X} {r : ℕ}

private lemma relative_theta_of_probe (h : ThomPair i j r)
    {f : X ⟶ probe (Sp K) r}
    (sq : IsPullback i D.toBase f (probeZero _ _)) :
    g.relative j _ (h.theta (Sp.pt s) ℂ) = g.chi ^ r • h.theta (Sp.pt s) ℂ := by
  have hp := thomPair_probeZero (Sp K) r
  obtain ⟨p, wp⟩ := h.toTruePair.exists_lift_open hp.toTruePair sq
  rw [← h.relPullH_theta hp (Sp.pt s) ℂ sq wp.w, relative_pull _ wp.w,
    relative_theta_probe, map_smul]

theorem relative_theta (h : ThomPair i j r) :
    g.relative j _ (h.theta (Sp.pt s) ℂ) = g.chi ^ r • h.theta (Sp.pt s) ℂ := by
  refine h.coeff_ext fun x => ?_
  obtain ⟨W,hx,f,sq⟩ := h.exists_local_probe x.1.support
  have hl := h.openSub W
  have ci := isPullback_of_hom (i.isPullback_openSub W)
  have cj := isPullback_of_hom (j.isPullback_openSub W)
  have hx' : x ∈ Set.range ((D.openImm (i.hom ⁻¹ᵁ W)).an (Sp.pt s)) := by
    rw [SFT.Hom.range_an, openImm_hom, Scheme.Opens.range_ι]
    exact hx
  obtain ⟨x,rfl⟩ := hx'
  rw [← hl.coeff_relPullH h ci cj.w, ← relative_pull g cj.w,
    ← hl.coeff_relPullH h ci cj.w, map_smul, hl.relPullH_theta h _ _ ci cj.w,
    relative_theta_of_probe g hl sq]

open scoped TensorProduct

omit [Purity] [AnRegular] in
lemma act_pair_eq_smul_iff {n : ℤ} (x : (Cell.pair j).HB (Sp.pt s) ℚ n) (c : ℂ) :
    g.act _ n (1 ⊗ₜ[ℚ] x) = c • (1 ⊗ₜ[ℚ] x) ↔
    let y := relExtendH ℚ ℂ (j.an (Sp.pt s)) n (pairB (Sp.pt s) ℚ n j x)
    g.relative j n y = c • y := by
  rw [← ((Cell.pair j).toBC s n).injective.eq_iff, ← actB_toBC, map_smul, toBC_tmul, one_smul,
      ← (pairB (Sp.pt s) ℂ n j).injective.eq_iff, ← relative_pairB, map_smul, pairB_castB]

lemma act_pair_theta (h : ThomPair i j r) (x : (Cell.pair j).HB (Sp.pt s) ℚ (2*r))
    (hx : pairB (Sp.pt s) ℚ _ j x = h.theta (Sp.pt s) ℚ) :
    g.act _ _ (1 ⊗ₜ[ℚ] x) = g.chi ^ r • (1 ⊗ₜ[ℚ] x) := by
  rw [act_pair_eq_smul_iff, hx, relExtendH_eq, h.relPostH_theta]
  exact g.relative_theta h

end BaseGauge

end OAI.NumberTheory.Transcendence
