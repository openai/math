module

public import OAI.NumberTheory.Langlands.Witt.Untilt

import OAI.NumberTheory.Langlands.Witt.PrimitiveQuotient
import OAI.NumberTheory.Langlands.BallField
import OAI.NumberTheory.Langlands.ValuationFraction

/-!
# Universal property of the untilt field

A map from the Witt ring to the integral ball of a normed field,
killing the primitive element and respecting norms on Teichmüller,
induces an isometric embedding of the untilt field. In particular
untilting at (p) returns the same field.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.unitBall

variable {K L : Type} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L]

public lemma norm_eq_of_associated {x y : unitBall K} (h : Associated x y) :
    ‖x‖ = ‖y‖ :=
  (dvd_iff_norm_le.mp h.symm.dvd).antisymm (dvd_iff_norm_le.mp h.dvd)

private local instance : IsFractionRing (unitBall K) K :=
  inferInstanceAs (IsFractionRing (integers K) K)

public lemma exists_lift (f : unitBall K →+* unitBall L) (hf : ∀ x, ‖f x‖ = ‖x‖) :
    ∃ g : K →+* L, (∀ x : unitBall K, g x = f x) ∧ Isometry g := by
  let f' := (unitBall L).subtype.comp f
  have hi : Function.Injective f' :=
    (AddMonoidHomClass.isometry_of_norm f' hf).injective
  refine ⟨IsFractionRing.lift hi, fun x => IsFractionRing.lift_algebraMap hi x, ?_⟩
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  obtain ⟨a,b,-,rfl⟩ := IsFractionRing.div_surjective (unitBall K) x
  rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap,
    norm_div, norm_div]
  exact congrArg₂ _ (hf a) (hf b)

omit [IsUltrametricDist K] in
public lemma surjective_of_ball (g : K →+* L) (hg : ∀ y : unitBall L, ∃ x, g x = y) :
    Function.Surjective g := by
  intro y
  obtain ⟨a,b,-,rfl⟩ := IsFractionRing.div_surjective (unitBall L) y
  obtain ⟨x,hx⟩ := hg a
  obtain ⟨z,hz⟩ := hg b
  exact ⟨x/z, by rw [map_div₀,hx,hz]; rfl⟩

end OAI.NumberTheory.Langlands.unitBall

namespace OAI.NumberTheory.Langlands.Witt.Untilt

open _root_.WittVector

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p] [CompleteSpace K]

local notation "A" => WittVector p (unitBall K)
variable {ξ : WittVector p (unitBall K)} (hξ : Primitive ξ)

public lemma exists_associated (x : unitBall (Untilt hξ)) :
    ∃ a, Associated (eval hξ (teichmuller p a)) x :=
  (untiltModel hξ).exists_associated hξ x

section

variable {R : Type*} [CommRing R] (f : WittVector p (unitBall K) →+* R)

public def desc (hf : f ξ = 0) : unitBall (Untilt hξ) →+* R :=
  (Ideal.Quotient.lift (Ideal.span {ξ}) f (by
    intro x hx
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul,hf,zero_mul])).comp (quotientEquiv hξ).symm.toRingHom

@[simp] public lemma desc_eval (hf : f ξ = 0) (x : A) :
    desc hξ f hf (eval hξ x) = f x := by
  rw [← quotientEquiv_mk, desc, RingHom.comp_apply, show
    ∀ y, (quotientEquiv hξ).symm.toRingHom (quotientEquiv hξ y) = y from
      (quotientEquiv hξ).symm_apply_apply]
  rfl

end

public lemma exists_lift {L : Type} [NormedField L] [IsUltrametricDist L]
    (f : A →+* unitBall L) (hk : f ξ = 0)
    (hn : ∀ a, ‖f (teichmuller p a)‖ = ‖a‖) :
    ∃ g : Untilt hξ →+* L, (∀ x, g (eval hξ x) = f x) ∧ Isometry g := by
  have h (x) : ‖desc hξ f hk x‖ = ‖x‖ := by
    obtain ⟨a,ha⟩ := exists_associated hξ x
    rw [unitBall.norm_eq_of_associated (ha.symm.map (desc hξ f hk)),
      unitBall.norm_eq_of_associated ha.symm,
      desc_eval, hn, norm_eval_teichmuller]
  obtain ⟨g,hg,hi⟩ := unitBall.exists_lift (desc hξ f hk) h
  exact ⟨g, fun x => by rw [hg,desc_eval], hi⟩

variable (h0 : ξ.coeff 0 = 0)

include h0 in
private lemma exists_baseEquiv :
    ∃ g : Untilt hξ ≃+* K, (∀ x, g (eval hξ x) = (x.coeff 0).val) ∧ Isometry g := by
  obtain ⟨g,hg,hi⟩ := exists_lift hξ constantCoeff h0
    (fun a => congrArg norm (teichmuller_coeff_zero p a))
  have hs : Function.Surjective g := by
    apply unitBall.surjective_of_ball
    intro y
    obtain ⟨x, rfl⟩ := constantCoeff_surjective p y
    exact ⟨_,hg x⟩
  exact ⟨RingEquiv.ofBijective g ⟨hi.injective,hs⟩, hg, hi⟩

public def baseEquiv (h0 : ξ.coeff 0 = 0) : Untilt hξ ≃+* K :=
  (exists_baseEquiv hξ h0).choose

@[simp] public lemma baseEquiv_eval (x) :
    baseEquiv hξ h0 (eval hξ x) = (x.coeff 0).val :=
  (exists_baseEquiv hξ h0).choose_spec.1 x

public lemma isometry_baseEquiv : Isometry (baseEquiv hξ h0) :=
  (exists_baseEquiv hξ h0).choose_spec.2

end OAI.NumberTheory.Langlands.Witt.Untilt
