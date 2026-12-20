module

public import OAI.NumberTheory.ShaAV.NN.Theory
public import OAI.NumberTheory.ShaAV.NN.Normal
import OAI.NumberTheory.ShaAV.NN.Witness
import OAI.NumberTheory.ShaAV.NN.Shear
import OAI.NumberTheory.ShaAV.NN.Lift
import OAI.NumberTheory.ShaAV.Smooth.Arith
import OAI.NumberTheory.ShaAV.Taylor.Weight
import OAI.NumberTheory.RankCircuits.Place.Basic

/-!
# Configuration with Hilbert bounds and interpolation
-/

set_option autoImplicit false

namespace SAV.NN

open OAI.NumberTheory.ShaFiniteness Filter Module

private structure Spec (X : AV) (D : Config X) : Prop where
  lower (n : ℕ) :
    D.e * (n + X.g).choose X.g ≤ finrank ℂ (X.forms (n + D.slack))
  upper (n : ℕ) :
    finrank ℂ (X.forms n) ≤ D.e * (n + D.slack + X.g).choose X.g
  defined (F : Amb) : X.Defined F → D.param.Defined F
  cert : Certified (D.param.arc 0).coord (fun i => if i.val + 1 = X.g then 1 else D.e)
    D.e D.slack

variable [Normalization]

private theorem finrank_forms {X : AV} (p : X.Params) (n : ℕ) :
    finrank ℂ (X.forms n) = finrank ℂ ↥(space (p.arc 0).coord ^ n) := by
  let V := MvPolynomial.homogeneousSubmodule X.ι ℂ n
  let f := X.ev.toLinearMap.domRestrict V
  let g := (MvPolynomial.aeval (p.arc 0).coord).toLinearMap.domRestrict V
  have he : f.ker = g.ker := by
    ext P
    change X.ev P.val = 0 ↔ MvPolynomial.aeval _ P.val = 0
    refine ⟨fun h => (p.arc 0).vanish P.property (fun x => ?_),
      Normalization.detect p p.reg_zero P.property⟩
    rw [← PV.ev_apply, h]
    rfl
  rw [PV.forms, space_pow, ← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict]
  exact f.quotKerEquivRange.finrank_eq.symm.trans (by rw [he]; exact g.quotKerEquivRange.finrank_eq)

variable [SmoothKit]

private theorem exists_config (X : AV) : ∃ D, Spec X D := by
  obtain ⟨p, c, hp, r⟩ := Normalization.exists_rec X
  haveI := NoZeroDivisors.to_isDomain (MvPowerSeries (Fin X.g) ℂ)
  obtain ⟨e, f, he, hf, hi, d, hu⟩ := r.exists_independent
  let s := Nat.card (Fin c → X.ι) * (c + 1) + (c + d)
  have hs : Nat.card (Fin c → X.ι) * (c + 1) ≤ s := Nat.le_add_right _ _
  have axes_dim (n : ℕ) : finrank ℂ ↥(axes (Fin X.g) ℂ ^ n) =
      (n + X.g).choose X.g := by
    rw [finrank_axes_pow_eq_card, Taylor.card_degree_le, Nat.card_fin]
  have lower (n : ℕ) : e * (n + X.g).choose X.g ≤ finrank ℂ (X.forms (n + s)) := by
    rw [finrank_forms p, ← axes_dim]
    haveI := r.finite_pow (n + s)
    exact (r.lower hf hi n).trans (Submodule.finrank_mono (r.mono (by unfold s; omega)))
  have upper (n : ℕ) : finrank ℂ (X.forms n) ≤ e * (n + s + X.g).choose X.g := by
    rw [finrank_forms p]
    apply (hu n).trans
    rw [axes_dim]
    exact Nat.mul_le_mul_left e (Nat.choose_le_choose _ (by unfold s; omega))

  by_cases h : X.g = 0
  · have hempty : IsEmpty (Fin X.g) := by rw [h]; infer_instance
    exact ⟨⟨e, he, p, s⟩, lower, upper, hp, he, c, r, hs, .inl hempty⟩
  let z : Fin X.g := ⟨X.g - 1, by omega⟩
  obtain ⟨a, N, ha, hz, hw⟩ := exists_line_witness z r hf hi ⊥
  obtain ⟨q, hq, rq, haxis⟩ := shear p r z a ha hz
  refine ⟨⟨e, he, q, s⟩, lower, upper, fun F hF => hq F (hp F hF),
    he, c, rq, hs, .inr ⟨z, N, if_pos ?_, fun i hne => if_neg ?_, ?_⟩⟩
  · dsimp [z]
    omega
  · intro hi'
    apply hne
    apply Fin.ext
    dsimp [z]
    omega
  · rwa [← haxis] at hw

open OAI.NumberTheory.RankCircuits

omit [Normalization] in
private theorem interpolation [NNData] (X : AV) (h : Spec X (NNData.data X)) :
    (∀ F : Amb, X.Defined F → X.JetSurj (· ∈ F)) ∧
    (X.Algebraic → ∀ᶠ p in cofinite, X.GoodJet p) := by
  let δ := (X.param.arc 0).coord
  obtain ⟨d, hd, _, hinterp⟩ :=
    (show Certified δ X.wt X.e X.jetSlack from h.cert).denominator
  have hs (T : Subring ℂ) (ht : coeffRing δ ≤ T) (hu : d⁻¹ ∈ T) : X.JetSurj (· ∈ T) := by
    intro n α
    obtain ⟨P, hP, hp, hinterp'⟩ := hinterp T ht hu n α
    refine ⟨P, hP, hp, fun β hβ => (hinterp' β hβ).trans ?_⟩
    by_cases he : β = α <;> simp [he]
  have hr {F : Amb} (hX : X.Defined F) : coeffRing δ ≤ F.toSubfield.toSubring :=
    coeffRing_le ((h.defined F hX).rat_arc_zero hX)
  refine ⟨fun F hX => hs _ (hr hX) (F.inv_mem (hr hX hd)), fun hAlg => ?_⟩
  obtain ⟨F, _, hF⟩ := hAlg.exists_defined
  have hg := cofinite_abs_le_one (⟨d⁻¹, F.inv_mem (hr hF hd)⟩ : F)
  rw [cofinite_place, cofinite_finPlace] at hg
  filter_upwards [hg] with p hp v hv K hK
  exact hs (K.toSubfield.toSubring ⊓ (cpInt p).toSubring.comap v.toRingHom)
    (le_inf (hr hK) (coeffRing_le hv)) ⟨K.inv_mem (hr hK hd), hp (padRes F v)⟩

public theorem exists_theory : ∃ D : NNData, @NNTheory D := by
  choose d hd using exists_config
  let D : NNData := ⟨d⟩
  exact ⟨D, {
    hilbert_lower := fun X => (hd X).lower
    hilbert_upper := fun X => (hd X).upper
    param_defined := fun X {_} => (hd X).defined _
    jetSurj := fun X {_} => (interpolation X (hd X)).1 _
    eventually_goodJet := fun X h => (interpolation X (hd X)).2 h
    detect := Normalization.detect
  }⟩

end SAV.NN
