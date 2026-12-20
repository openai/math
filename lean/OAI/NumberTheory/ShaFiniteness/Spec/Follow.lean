module

public import OAI.NumberTheory.ShaFiniteness.Spec.Term
import OAI.NumberTheory.ShaFiniteness.Pad.Global

/-!
# Interpolation on inertia tuples
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Ram Polynomial

variable {K : Amb} [NumberField K] {q : Nat.Primes}

private lemma int_poly (e : Pad q) (P : ℂ[X])
    (h : ∀ i, ‖e (P.coeff i)‖ ≤ 1) (n i : ℕ) :
    ‖e ((P.comp (X^n - 1)).coeff i)‖ ≤ 1 := by
  let R := Subring.comap e.toRingHom (cpInt q).toSubring
  have hh : (P.coeffs : Set ℂ) ⊆ R := by
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_coeffs_iff.mp hx
    exact h k
  have he : ((P.toSubring R hh).comp (X^n - 1)).map R.subtype =
      P.comp (X^n - 1) := by simp [Polynomial.map_comp]
  rw [← he, coeff_map]
  exact (((P.toSubring R hh).comp (X^n - 1)).coeff i).property

lemma Opens.expand {θ} (h : Opens K q θ)
    (e : Pad q) (z : AutC) {x} (hx : x ∈ loc K e) (hi : ‖e x‖ ≤ 1) :
    ∃ P : ℂ[X], (∀ i, ‖e (P.coeff i)‖ ≤ 1) ∧
      ∀ g ∈ inertia e, P.eval (g (z θ)) = g x := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨P,hP,hval⟩ := (hn e z).expand hx hi
  refine ⟨_,int_poly e P hP n,fun g hg => ?_⟩
  have t := hval (mk K ⟨g,hg⟩)
  rw [rep_mk _ (hn e z).mem, rep_mk _ hx] at t
  simpa using t

namespace Term.Over
variable {E : Geo} {u : Param} {t : Term E} {σ τ : Gal(K/ℚ)}

private lemma difference (h : t.Over K) (e : Pad q)
    {g} (hg : g ∈ inertia e) (hc : Covers g (σ⁻¹ * τ)) :
    let A := t.T.ctr e - t.T.twist (above τ)⁻¹ t.hor
    t.z σ - t.z τ = E.auto g A - A := by
  dsimp only
  have cv := hc.mul (covers_above τ).inv
  rw [mul_inv_cancel_right] at cv
  rw [← t.T.sub_twist, t.T.defined_ctr e g (fixes_padQ_of_inertia hg),
    ← t.T.twist_mul, cv.twist (covers_above σ).inv h, z,z,arg,arg]
  abel

variable [IsGalois ℚ K] {B : Arena E u K}

lemma follows_open (h : t.Over K) (w : FinEmb K q) (τ : Gal(K/ℚ))
    (ho : Opens K q B.theta) :
    B.Follows w τ t.z := by
  obtain ⟨e,he⟩ := padRes_surjective K q (w.comp τ)
  obtain ⟨g,hτ,hg⟩ := lifts_vertical he
  have ctr : padQ e ≤ loc K e :=
    (le_sup_left : padQ e ≤ ur e).trans ur_le_loc
  refine ⟨e,RingHom.congr_fun he, loc K e,le_loc, _,
    ((t.T.defined_ctr e).mono ctr).sub ((h.twist (above τ)⁻¹).mono le_loc),
    g,hτ, fun σ hi => difference h e (hg σ hi).1 (hg σ hi).2, ?_⟩
  intro x hx hi
  obtain ⟨P,hP,hv⟩ := ho.expand e (above τ)⁻¹ hx hi
  refine ⟨P,hP,fun σ hσ => ?_⟩
  obtain ⟨hin,hc⟩ := hg σ hσ
  have cv := hc.mul (covers_above τ).inv
  rw [mul_inv_cancel_right] at cv
  have ht : g σ ((above τ)⁻¹ B.theta) = B.h σ := cv B.theta
  rw [← ht]
  exact hv _ hin

lemma follows {L : Amb} [NumberField L] (h : t.Over L) (r : Ready B L)
    (hq : B.Hot q) (w : FinEmb K q) (τ : Gal(K/ℚ)) :
    (∀ σ, IsInertia w (σ * τ⁻¹) → t.z σ = t.z τ) ∨ B.Follows w τ t.z := by
  obtain ⟨e,rfl⟩ := padRes_surjective K q w
  apply or_iff_not_imp_left.mpr
  intro hn
  push Not at hn
  obtain ⟨σ,hi,hne⟩ := hn
  obtain ⟨g,hg,nf⟩ := h.movement r.le e hi hne
  have := pads
  exact (h.mono r.le).follows_open _ _
    (r.protect q hq (fun hu => nf (Pads.unram_iff_inertia.mp hu e g hg))).1

end Term.Over
end OAI.NumberTheory.ShaFiniteness.Spec
