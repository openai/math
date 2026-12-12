module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.Weighted
public import OAI.NumberTheory.Transcendence.Modularity.Pat.WeightLocal
public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalCongr
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmSimple

/-!
# Attachment in arbitrary weight

The graph-algebra representation satisfies the local formulas by
the transfer principle: oddness unconditional; unramified on
spherical points; central determinant unconditional; inertial
trace via local tests acting as projectors. We require no
purity/monodromy for the higher weights here.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local Filter Topology
open Nat (Primes)

namespace Pat.Weight

open GLq

variable {p q : Primes} {e : Entry} {ρ : Res p} {D : Systems}

namespace Model

variable {r : GR GQ (Hub e ρ)} (h : Model D r)
include h

lemma tr (f : TwoPt ρ) (g : GQ) :
    point (some f) (r.tr g) = (D f.val).tr g := by
  obtain ⟨s, hs⟩ := h.change f
  rw [← GR.tr_map, hs, GR.tr_change]

lemma det (f : TwoPt ρ) (g : GQ) :
    point (some f) (r.det g).val = ((D f.val).det g).val := by
  obtain ⟨s, hs⟩ := h.change f
  have : (r.map (point (some f))).det g = (D f.val).det g := by rw [hs, GR.det_change]
  rw [GR.det_map] at this
  exact congrArg Units.val this

variable [Packets] [Lattice]

lemma odd : r.det conjQ = -1 := by
  refine Units.ext (separated h.good h.residual _ (-1) fun f => ?_)
  rw [h.det, h.attached₂.odd, map_neg, map_one]
  rfl

lemma unram (hne : q ≠ p) (hq : e.Good q) :
    ((r.map (value none)).loc q).Unram := by
  intro g hg
  rw [← map_one ((r.map (value none)).loc q)]
  refine Matrix.GeneralLinearGroup.ext (fun i j => ?_)
  rw [GR.loc_apply, GR.loc_apply, GR.map_apply_apply, GR.map_apply_apply, ← sub_eq_zero, ← map_sub]
  apply oToC_injective p
  rw [map_zero]
  refine h.fixed hne _ 0 le_rfl ((e.good_iff q).mp hq) ?_ ?_
  · simp
  intro f hf u hu
  obtain ⟨s, hs⟩ := h.change f
  have hur : ((r.map (point (some f))).loc q).Unram := by
    rw [hs, GR.loc_change]
    exact (h.attached₂.unram _ hne ((f.val.good_iff q).mpr hf)).change _
  rw [map_sub, ← GR.map_apply_apply, ← GR.map_apply_apply, ← GR.loc_apply, ← GR.loc_apply,
    hur g hg, map_one, sub_self, zero_smul, map_zero, LinearMap.zero_apply]

variable [GLq.Theory]

lemma compat (hne : q ≠ p) :
    Compat (e.loc q) ((r.map (point none)).loc q) := by
  constructor
  · intro χ hc x g hg
    rw [GR.det_loc, GR.det_map]
    have nt : (e.loc q).Fixed ⊥ ≠ ⊥ := by
      have := (e.hasFactor q).ai.nontrivial
      obtain ⟨v, hv⟩ := exists_ne (0 : e.loc q)
      exact (Submodule.ne_bot_iff _).mpr ⟨v, Rep.le_stab.mp bot_le, hv⟩
    refine h.fixed hne (r.det (loc q g)).val
      ((ν q x)⁻¹ • MonoidAlgebra.of ℂ _ (z q x)) bot_le nt ?_ ?_
    · intro v _
      rw [map_smul, LinearMap.smul_apply, act_of, hc x v, smul_smul, div_eq_inv_mul]
    · intro f _ u _
      obtain ⟨χ', hc', -⟩ := Classify.central_exists (f.val.generic q)
      rw [map_smul, LinearMap.smul_apply, act_of, hc' x u, smul_smul, h.det, ← GR.det_loc,
        (h.attached₂.compat _ hne).det hc' hg, div_eq_inv_mul]
  · intro α β hp x g hg
    obtain ⟨t, hle, -, ht, k⟩ := Types.param_test (iner q α) (iner q β)
    obtain ⟨Z, hZ⟩ := k x
    rw [GR.tr_loc, GR.tr_map]
    refine h.tested hne hle ((ht _ (e.generic q)).mpr ⟨_, _, hp, rfl, rfl⟩) _ Z
      (hZ _ (e.generic q) _ _ hp) ?_
    intro f hm a v
    obtain ⟨α', β', hp', -⟩ := (ht _ (f.val.generic q)).mp hm
    rw [h.tr, ← GR.tr_loc, (h.attached₂.compat _ hne).trace hp' hg]
    exact hZ _ (f.val.generic q) α' β' hp' a v

omit h [Lattice] in
lemma compat_frob {σ : GR (GQp q) ℂ} (hc : Compat (e.loc q) σ) (hq : e.Good q) :
    σ.tr (Frob q) = e.T q ∧ (σ.det (Frob q)).val = q * e.S q := by
  obtain ⟨α, β, hp, -⟩ := (Spherical.k_iff (e.generic q)).mp ((e.good_iff q).mp hq)
  have hpar : HasParam (e.loc q) α β := Or.inl hp
  have hf : IsArt q (πq q) (Frob q) := by
    rw [show πq q = primeElt q from Units.ext (val_πq q)]
    exact isArt_art (primeElt q)
  obtain ⟨t, s⟩ := e.satake hq hpar
  rw [hc.trace hpar hf, hc.det_param hpar hf, t, s, centVal, mul_div_cancel₀ _
    (Nat.cast_ne_zero.mpr q.prop.ne_zero)]
  exact ⟨rfl, rfl⟩

lemma attached : e.Attached ρ (r.map (value none)) := by
  refine ⟨h.continuous, h.reduce, ?_, h.unram, ?_, ?_⟩
  · rw [GR.det_map, h.odd]
    exact Units.ext (show value (e := e) (ρ := ρ) none (-1) = -1 by simp)
  · intro q hne hq
    have := (compat_frob (h.compat hne) hq).1
    rw [GR.tr_loc, GR.tr_map] at this
    rw [GR.tr_map]
    exact this
  · intro q hne hq
    have := (compat_frob (h.compat hne) hq).2
    rw [GR.det_loc, GR.det_map] at this
    rw [GR.det_map]
    exact this

lemma has_reference (hne : q ≠ p) (hs : Super (e.loc q)) :
    ∃ f : NF 0, URTwist (e.loc q) (f.loc q) := by
  obtain ⟨t, ht, -, hm, kt⟩ := Types.super_test (e.generic q) hs
  obtain ⟨f, hf⟩ := h.witness hne ht.le hm
  exact ⟨f.val, (kt _ (f.val.generic q) hf).2⟩

variable [FrobeniusDensity]
variable {s : GR GQ (OBar p)} (ha : e.Attached ρ s)
include ha

lemma compatible (hne : q ≠ p) :
    Compat (e.loc q) ((s.loc q).map (oToC p)) := by
  have hm := h.compat hne
  constructor
  · intro χ hc x g hg
    rw [GR.det_map, GR.det_loc, ha.det_unique h.attached, GR.det_map,
      ← hm.det hc hg, GR.det_loc, GR.det_map]
    rfl
  · intro α β hp x g hg
    rw [GR.tr_map, GR.tr_loc, ha.tr_unique h.attached, GR.tr_map,
      ← hm.trace hp hg, GR.tr_loc, GR.tr_map]
    rfl

lemma matches_reference (hne : q ≠ p) (hs : Super (e.loc q)) {k : NF 0}
    (hk : URTwist (e.loc q) (k.loc q)) {g} (hg : g ∈ inertia q) :
    oToC p ((s.loc q).tr g) = ((D k).loc q).tr g := by
  rw [GR.tr_loc, ha.tr_unique h.attached, GR.tr_map]
  obtain ⟨t, ht, -, hm, kt⟩ := Types.super_test (e.generic q) hs
  refine h.constant hne ht.le hm (r.tr (loc q g)) (fun f hf => ?_)
  obtain ⟨hs', hk'⟩ := kt _ (f.val.generic q) hf
  obtain ⟨χ, hi, he⟩ := (URTwist.symm hk').trans hk
  rw [h.tr]
  exact h.attached₂.super_congr f.val k hne hs' hi he _ hg

end Model

end Pat.Weight

open Pat.Weight

theorem Weighted.assemblyStep
    [Packets] [GLq.Theory] [Pat.Weight.Lattice]
    [DelTwo] [FrobeniusDensity] [MixedTate.Modular.Weight.Theory] :
    Weighted where
  exists_attached {p _ _} hρ he := by
    obtain ⟨_, hD⟩ := DelTwo.exists_rho p
    obtain ⟨_, h⟩ := model_exists hρ he hD
    exact ⟨_, h.attached⟩
  compat {p _ _ _ _} hρ ha hne := by
    obtain ⟨_, hD⟩ := DelTwo.exists_rho p
    obtain ⟨_, h⟩ := model_exists hρ (ha.residual hρ) hD
    exact h.compatible ha hne
  super_congr {p q _ _ e e' _ _} hρ ha hρ' ha' hne hs χ hi he g hg := by
    obtain ⟨_, hD⟩ := DelTwo.exists_rho p
    obtain ⟨_, h⟩ := model_exists hρ (ha.residual hρ) hD
    obtain ⟨_, h'⟩ := model_exists hρ' (ha'.residual hρ') hD
    obtain ⟨k, hk⟩ := h.has_reference hne hs
    have hk' : GLq.URTwist (e'.loc q) (k.loc q) :=
      (GLq.URTwist.symm ⟨χ, hi, he⟩).trans hk
    have hs' := (GLq.Classify.super_twist hs χ).congr he.symm
    exact oToC_injective p ((h.matches_reference ha hne hs hk hg).trans
      (h'.matches_reference ha' hne hs' hk' hg).symm)


end OAI.NumberTheory.Transcendence.Modularity
