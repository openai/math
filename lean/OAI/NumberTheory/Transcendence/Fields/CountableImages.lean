module

public import Mathlib.Analysis.Complex.Basic
import OAI.NumberTheory.Transcendence.Deep.Fontaine.Embed
import Mathlib.RingTheory.Localization.Cardinality

/-! # Conjugacy of countable subrings of the complex numbers -/

namespace OAI.NumberTheory.Transcendence.Fields

open Cardinal in
/-- Two maps with the same kernel and countable image agree up to an automorphism. -/
public theorem conjugate_of_countable {R : Type*} [Ring R] (f g : R →+* ℂ)
    (c : (Set.range f).Countable) (h : ∀ r, f r = 0 ↔ g r = 0) :
    ∃ σ : ℂ ≃+* ℂ, ∀ r, σ (f r) = g r := by
  let u := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective
    ⟨g, fun x hx => (h x).mp (congrArg Subtype.val (RingHom.mem_ker.mp hx))⟩
  have e (r) : u (f.rangeRestrict r) = g r :=
    RingHom.liftOfSurjective_comp_apply ..
  have inj : Function.Injective u := by
    rw [injective_iff_map_eq_zero u]
    intro x
    obtain ⟨r,rfl⟩ := f.rangeRestrict_surjective x
    rw [e]
    exact fun hx => Subtype.ext ((h r).mpr hx)
  have i : Function.Injective f.range.subtype := Subtype.val_injective
  have : Countable f.range := c.to_subtype
  have sm : #(FractionRing f.range) < 𝔠 := by
    rw [mk_fractionRing]
    exact mk_le_aleph0.trans_lt aleph0_lt_continuum
  -- Fraction passage as in Deep.pEmbed_conjugate.
  obtain ⟨σ,hσ⟩ := (Deep.Room.of_small sm (IsFractionRing.lift i)).conjugate
    (Deep.Room.of_small sm (IsFractionRing.lift inj))
  refine ⟨σ,fun r => ?_⟩
  have h := hσ (algebraMap _ _ (f.rangeRestrict r))
  rw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap, e] at h
  exact h

end OAI.NumberTheory.Transcendence.Fields
