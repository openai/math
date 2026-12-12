module

public import OAI.NumberTheory.Transcendence.ACF.Spread
public import OAI.NumberTheory.Transcendence.ACF.Core

import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.Order.Filter.FilterProduct
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-! # Countable saturation and assembly of transfer

A sequence of tuples in ℂ has an ultralimit for all our formulas:
use cardinality to embed an ultrapower back into ℂ over qbar.
This yields compactness for increasing covers by uniformly-described
sets. No further uniformity in the covering sequence required.
-/

namespace OAI.NumberTheory.Transcendence.ACF
namespace Compactness

open Effective MvPolynomial Cardinal Filter

local notation "U" => (Ultrafilter.toFilter (hyperfilter ℕ))

lemma ultraEmb : ∃ q : (ℕ → ℂ) →+* ℂ,
    (∀ a : qbar, q (fun _ => a) = a) ∧
    ∀ x, q x = 0 ↔ (∀ᶠ k in U, x k = 0) := by
  let π := Germ.coeRingHom (R := ℂ) U
  let := (π.comp (algebraMap qbar (ℕ → ℂ))).toAlgebra
  obtain ⟨e⟩ : Nonempty (Germ U ℂ →ₐ[qbar] ℂ) := by
    apply Fields.algHom_trdeg
    obtain ⟨s,hs⟩ := exists_isTranscendenceBasis qbar (Germ U ℂ)
    obtain ⟨t,ht⟩ := exists_isTranscendenceBasis qbar ℂ
    have hq : #↥qbar ≤ ℵ₀ :=
      (Algebra.IsAlgebraic.cardinalMk_le_max ℚ _).trans (max_le mk_le_aleph0 le_rfl)
    rw [lift_id, lift_id, ← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg,
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _
        ht hq (mk_complex.symm ▸ aleph0_lt_continuum)]
    have hπ : Function.Surjective π := fun x => Germ.inductionOn x fun y => ⟨y,rfl⟩
    refine (mk_subtype_le _).trans ((mk_le_of_surjective hπ).trans ?_)
    rw [mk_arrow, lift_id, lift_id, mk_complex, mk_nat, continuum_power_aleph0]
  refine ⟨e.toRingHom.comp π, e.commutes, fun x => (map_eq_zero e).trans ?_⟩
  exact Germ.coe_eq (f := x) (g := fun _ => 0)

lemma holds_ultra {q : (ℕ → ℂ) →+* ℂ} (hq : ∀ x, q x = 0 ↔ (∀ᶠ k in U, x k = 0))
    {I : Type} {φ : Formula I} {v : ℕ → I → ℂ}
    (h : holds φ (fun i => q (fun k => v k i))) :
    ∀ᶠ k in U, holds φ (v k) := by
  have poly (f : MvPolynomial I ℤ) :
      aeval (fun i => q (fun k => v k i)) f = 0 ↔ ∀ᶠ k in U, aeval (v k) f = 0 := by
    let a i k := v k i
    rw [← show q (aeval a f) = aeval (fun i => q (fun k => v k i)) f from
          comp_aeval_apply a q.toIntAlgHom f, hq]
    exact eventually_congr (Eventually.of_forall fun k => iff_of_eq (congrArg (· = 0)
      (comp_aeval_apply a (Pi.evalAlgHom ℤ _ k) f)))
  obtain ⟨c,hc,h₁,h₂⟩ := h
  have e₁ : ∀ᶠ k in U, ∀ f ∈ c.1, aeval (v k) f = 0 :=
    (eventually_all_finite c.1.finite_toSet).mpr fun f hf => (poly f).mp (h₁ f hf)
  have e₂ : ∀ᶠ k in U, ∀ f ∈ c.2, aeval (v k) f ≠ 0 :=
    (eventually_all_finite c.2.finite_toSet).mpr fun f hf =>
      Ultrafilter.eventually_not.mpr ((poly f).not.mp (h₂ f hf))
  exact (e₁.and e₂).mono fun _ hk => ⟨c,hc,hk⟩

local notation "W" => World.complex

lemma realize [Logic] [EnumQbar] {n : ℕ} (p : (Fin n → ℂ) → Prop)
    (hp : Can (mapper W p)) :
    ∃ φ : Formula Symbols, ∀ x : ℕ → ℂ,
      holds φ (interp W x) ↔ p (fun i => x i.val) := by
  have : Can (FIND φ : Formula Symbols, ∀ x : ℕ → ℂ,
      holds φ (interp W x) ↔ p (fun i => x i.val)) := by
    eff_apply find_forall _ (ℕ → ℂ)
      (fun x φ => holds φ (interp W x) ↔ p (fun i => x i.val))
    · eff
    eff_intro x
    let Γ : Scene W := ⟨n, fun i => x i.val⟩
    eff_have : arity Γ
    · eff_change getE n; eff
    eff_have : sd Γ (Γ.vars)
    · acf_rep
      acf_eff
    eff_have h : sd Γ (p (fun i => x i.val))
    · eff_apply hp Γ Γ.vars
      all_goals acf_eff
    acf_rep at h
    eff_obtain φ hφ := h
    eff_use φ
    · eff
    · exact hφ x (fun _ => rfl)
  obtain ⟨φ,hφ,_⟩ := can_eFind_iff.mp this
  exact ⟨φ,hφ⟩

lemma lim_tuple [Logic] [EnumQbar] {n : ℕ} (x : ℕ → Fin n → ℂ) :
    ∃ y, ∀ p : (Fin n → ℂ) → Prop, Can (mapper W p) → p y → ∀ᶠ k in U, p (x k) := by
  obtain ⟨q,hq,h0⟩ := ultraEmb
  let a k i := if h : i < n then x k ⟨i,h⟩ else 0
  let b i := q (fun k => a k i)
  refine ⟨fun i => b i.val, fun p hp hy => ?_⟩
  obtain ⟨φ,hφ⟩ := realize p hp
  have e : interp W b = fun i => q (fun k => interp W (a k) i) := by
    funext i
    cases i with
    | inl z => exact (hq z).symm
    | inr => rfl
  have h := (hφ b).mpr hy
  rw [e] at h
  refine (holds_ultra h0 (v := fun k => interp W (a k)) h).mono fun k hk => ?_
  simpa [a] using (hφ _).mp hk

lemma lim_present [Logic] [EnumQbar] {X : Type} [SRep W X] {s : Set X}
    (hs : Can (presentSub (w := W) s)) {x : ℕ → X} (hx : ∀ k, x k ∈ s) :
    ∃ y ∈ s, ∀ p : X → Prop, Can (mapper W p) → p y → ∀ᶠ k in U, p (x k) := by
  obtain ⟨n,hn⟩ := can_eSome_iff.mp hs
  obtain ⟨f,hf⟩ := can_eSome_iff.mp hn.right
  obtain ⟨rfl,hf⟩ := can_ensureE_iff.mp hf
  choose a ha using hx
  obtain ⟨b,hb⟩ := lim_tuple a
  refine ⟨_, Set.mem_range_self b, fun p hp hy => ?_⟩
  exact (hb (fun u => p (f u)) (by acf_eff) hy).mono fun k hk =>
    show p (x k) from (ha k) ▸ hk

end Compactness

open Effective Spread Filter

public theorem Transfer.assemblyStep [Logic] [EnumQbar] : Transfer where
  decide := Closed.decide (algebraMap qbar ℂ)
  decide_alg := Closed.decide (RingHom.id qbar)
  emb := Closed.emb
  spread := Closed.spread
  spread_int := by
    eff_intro l
    eff_change large (fun _ ι => ∀ x ∈ l, ‖ι x‖ ≤ 1)
    eff
  spread_gl := by
    eff_intro' n l
    eff_change large (fun _ ι => ∀ x ∈ l, MumfordTate.J.IsInt (Matrix.GeneralLinearGroup.map ι x))
    eff
  compactness_on s P hs hp hmono hcov := by
    by_contra! h
    choose x hx hx' using h
    obtain ⟨y,hy,hlim⟩ := Compactness.lim_present hs hx
    obtain ⟨i,hi⟩ := hcov y hy
    obtain ⟨k,hk,hik⟩ := ((hlim (P i) (hp i) hi).and
      ((eventually_ge_atTop i).filter_mono Nat.hyperfilter_le_atTop)).exists
    exact hx' k (hmono i k hik _ (hx k) hk)

end OAI.NumberTheory.Transcendence.ACF
