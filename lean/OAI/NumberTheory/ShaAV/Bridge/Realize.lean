module

public import OAI.NumberTheory.ShaAV.Bridge.Stamps
public import OAI.NumberTheory.ShaAV.Bridge.Estimates
public import OAI.NumberTheory.ShaAV.MX.Arena
import OAI.NumberTheory.ShaFiniteness.Spec.Table
import OAI.NumberTheory.ShaFiniteness.Spec.Follow
import OAI.NumberTheory.ShaFiniteness.Pad.Global

/-!
# One arena, all switches

Adapted from `ShaFiniteness.Spec.{Follow,Table,Main}`. A catalog with
compatible arena supplies all required shifts. Each switch pays
for all of its nonconstant inertia components but on each component
uses polynomial interpolation with the same parameter θ. The two
events and shifts are realized with **one** switch via stamps on
active branches.
-/

@[expose] public section
noncomputable section

namespace SAV.Bridge

open OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits MX
open Spec (above)

variable {X : AV} {F : Amb} {d : X.Defined F} [NumberField F]

structure Compatible (A : DynData X) (C : Catalog d A.exc A.p A.tor) : Prop where
  good : ∀ q ∉ A.exc, Good X F q
  ready : ∀ i, Ready A.u A.K A.theta (C.L i)
  subset : C.Z ⊆ A.Z
  active_eq : A.active = active F A.K
  mark_act (σ t) :
    mark A.tor (A.action σ t) = (X.auto d).act (branch F σ) (mark A.tor t)

variable {A : DynData X}

section Follows
open Ram
attribute [local instance] pads

variable {q : Nat.Primes}

private lemma follows_open (le : F ≤ A.K) (hu : Unram F q)
    (t : Term (X.auto d)) (h : t.T.Defined A.K t.hor)
    (w : FinEmb A.K q) (τ : Gal(A.K/ℚ)) (ht : τ ∈ active F A.K)
    (ho : Spec.Opens A.K q A.theta) :
    A.Follows w τ t.z := by
  obtain ⟨e, he⟩ := padRes_surjective A.K _ (w.comp τ)
  obtain ⟨g, hτ, hg⟩ := Spec.lifts_vertical he
  have ctr : padQ e ≤ loc A.K e :=
    (le_sup_left : padQ e ≤ ur e).trans ur_le_loc
  refine ⟨e, RingHom.congr_fun he, loc A.K e, le_loc,
    t.T.ctr e - t.T.act (branch F τ)⁻¹ t.hor, ?_, g, hτ, ?_, ?_⟩
  · rw [← X.auto_defined_of_le d (le.trans le_loc)]
    exact ((t.T.defined_ctr e).mono ctr).sub_twist ((t.conjugate h _).mono le_loc)
  · intro σ hi
    obtain ⟨hin, hc⟩ := hg σ hi
    have hf := Pads.unram_iff_inertia.mp hu e _ hin
    exact ⟨d hf, t.difference h ((active_both le hu hi).mpr ht) ht e
      (g := ⟨_, hf⟩) hin hc⟩
  · intro x hx hi
    obtain ⟨P, hP, hv⟩ := ho.expand e (above τ)⁻¹ hx hi
    refine ⟨P, hP, fun σ hσ => ?_⟩
    obtain ⟨hin, hc⟩ := hg σ hσ
    have cv := hc.mul (Spec.covers_above τ).inv
    rw [mul_inv_cancel_right] at cv
    have hh : g σ ((above τ)⁻¹ A.theta) = A.h σ := cv A.theta
    rw [← hh]
    exact hv _ hin

private lemma follows (le : F ≤ A.K) (hu : Unram F q)
    (t : Term (X.auto d)) {L : Amb} [NumberField L]
    (h : t.T.Defined L t.hor) (r : Ready A.u A.K A.theta L)
    (w : FinEmb A.K q) (τ : Gal(A.K/ℚ)) :
    (∀ σ, IsInertia w (σ * τ⁻¹) → t.z σ = t.z τ) ∨ A.Follows w τ t.z := by
  obtain ⟨e, rfl⟩ := padRes_surjective _ _ w
  apply or_iff_not_imp_left.mpr
  intro hn
  push Not at hn
  obtain ⟨σ, hi, hne⟩ := hn
  obtain ⟨ht, g, hg, nf⟩ := t.movement le hu r.le h hi hne
  exact follows_open le hu t (h.mono r.le) _ _ ht
    (r.protect q (fun hu => nf (Pads.unram_iff_inertia.mp hu e g hg))).1

end Follows

namespace Compatible

variable {C : Catalog d A.exc A.p A.tor} (facts : Facts X)

lemma holds (c : Compatible A C) : C.Holds A.K :=
  fun i => (c.ready i).le

lemma good_p (c : Compatible A C) : Good X F A.p :=
  c.good _ C.timing.clean

variable [ArchTorusKit] [X.Algebraic] {M : Type}

include facts

private lemma switch (c : Compatible A C) (j : Job A.u)
    (β : A.u.Index → M → ℤ) (hb : ∀ i m, |β i m| ≤ A.u.r) :
    ∃ S : SwitchV A.arena M, S.β = β ∧ S.z = fun i => (C.terms j i).z := by
  refine ⟨⟨β, hb, fun i => (C.terms j i).z, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro i σ h
    exact (C.terms j i).z_off (c.active_eq ▸ h)
  · refine ⟨fun i σ => c.subset (C.mem j i σ), C.height facts c.holds j, ?_⟩
    intro q hq w τ i
    obtain ⟨_, h⟩ := C.over_terms j i
    exact follows c.holds.le (c.good q hq.1).unram _ h (c.ready _) w τ
  · intro s hs
    exact light (C.terms j) c.holds.le (fun i => C.L (j.restrict i))
      (by simp [Nat.card_eq_fintype_card]) (fun i => c.ready _) (C.over_terms j) s
      (fun q hq => (c.good q (hs q hq).1).unram)

variable [MetricKit] [X.Standard]

private lemma shift (c : Compatible A C) (j : Job A.u)
    (S : SwitchV A.arena M) {β} (hb : S.β = β) (hz : S.z = fun i => (C.terms j i).z)
    (e : Pad A.p) (σ : Gal(A.K/ℚ)) (tag sh : M → A.u.Γ)
    (v w : A.u.Index → A.u.Γ)
    (sv : ∀ i, Stamp A.tor ((above σ).trans e) (C.terms j i).T (C.terms j i).ver (v i))
    (sw : ∀ i, Stamp A.tor e (C.terms j i).T (C.terms j i).hor (w i))
    (hv : ∀ m, tag m = ∑ i, β i m • v i)
    (hw : ∀ m, sh m = ∑ i, β i m • w i) :
    S.CanShift (padRes A.K e) σ tag sh := by
  intro ha
  have ha' : σ ∈ active F A.K := c.active_eq ▸ ha
  refine ⟨fun i => v i - (A.arena.action σ).symm (w i),
    ⟨(above σ).trans e, RingHom.congr_fun (Spec.vertical_res e σ), ?_⟩,
    A.arena.action σ, ?_⟩
  · intro i
    rw [hz]
    dsimp only
    erw [(C.terms j i).z_on ha']
    refine hit facts c.good_p.slack (C.terms j i) (branch F σ) (fun z => by rw [branch_on ha']; rfl)
      (sv i) (sw i) (y := (A.action σ).symm (w i)) ?_
    rw [← c.mark_act, AddEquiv.apply_symm_apply]
  · intro m
    rw [hb, hv, hw]
    simp only [smul_sub, Finset.sum_sub_distrib, map_neg, map_sub, map_sum,
      map_zsmul, AddEquiv.apply_symm_apply]
    abel

lemma prepared (c : Compatible A C) : ∃ q, A.arena.Prepared q := by
  obtain ⟨q, hq⟩ := c.holds.success facts c.good_p.slack
  refine ⟨q, ?_⟩
  intro e he τ M x z b
  let j : Job A.u := ⟨e, he, τ⟩
  obtain ⟨β, hb, hw, hv⟩ := C.code.keys j x z b
  obtain ⟨S, hβ, hz⟩ := c.switch facts j β hb
  refine ⟨S, fun ℓ => event S _ _ hq (c.holds.flash j ℓ) ?_⟩
  intro pad σ ok flash ok'
  exact c.shift facts j S hβ hz pad σ _ _ _ _
    (ok'.ver j) (ok.hor flash) (hv _) (hw _ _)

end Compatible

end SAV.Bridge
