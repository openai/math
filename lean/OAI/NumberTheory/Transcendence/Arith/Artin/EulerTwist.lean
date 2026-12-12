module

public import OAI.NumberTheory.Transcendence.Arith.Relative
public import OAI.NumberTheory.Transcendence.Arith.CFT.GalLocalLemmas
public import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas
import OAI.NumberTheory.Transcendence.Arith.CFT.Twisting

/-!
# Twists locally unramified with prescribed value

Variant of `CFT.Twisting` test construction, generalized from
character values to arbitrary roots of unity; reuses order argument.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith.CFT
open Descent Local

variable {K : IntermediateField ℚ ℂ} [NumberField K] (v : FinPlace K)
  {m : ℕ} (φ : (ZMod m)ˣ →* qbar)
  (hm : ¬ v.resPrime.val ∣ m)

include hm in
private lemma mod_frob :
    (modCyc m (arithFrob v)).val = v.asIdeal.absNorm := by
  simpa [resCard_eq_absNorm] using (arithFrobAt_spec K (pointAt v)).modCyc_inv hm

include hm in
private lemma atPrime_cyc :
    (cycChar K φ).atPrime v = φ (modCyc m (arithFrob v)) := by
  have hu : (cycChar K φ).IsUnramified v := by
    rintro _ ⟨g,hg,rfl⟩
    change φ (modCyc m (resQ (pointAt v) g)) = 1
    exact (congrArg φ (modCyc_inertia (pointAt v) hg hm)).trans (map_one _)
  rw [Char.atPrime, ite_eq_left hu]; rfl

private lemma power_test {q d : ℕ} (hq : 1 < q) (hd : 0 < d)
    (a : (ZMod (q^d - 1))ˣ) (ha : a.val = q) :
    orderOf a = d := by
  have he (m : ℕ) : a ^ m = 1 ↔ q^d - 1 ∣ q^m - 1 := by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, ha, Units.val_one,
      ← ZMod.natCast_eq_zero_iff, Nat.cast_sub (one_le_pow₀ hq.le), Nat.cast_pow, Nat.cast_one,
      sub_eq_zero]
  rw [orderOf_eq_iff hd]
  refine ⟨(he _).mpr dvd_rfl, fun m hm hm' h => ?_⟩
  have h1 : 1 < q^m := one_lt_pow₀ hq hm'.ne'
  have h2 := Nat.le_of_dvd (Nat.sub_pos_of_lt h1) ((he _).mp h)
  have h3 : q^m < q^d := pow_lt_pow_right₀ hq hm
  omega


theorem exists_atPrime (z : qbar) (hz : IsOfFinOrder z) :
    ∃ χ : GalChar K, χ.atPrime v = z ∧
      ∀ {L : IntermediateField ℚ ℂ} [NumberField L] (e : K ≤ L) (w : FinPlace L),
        w.comap (inc e) = v → (χ.baseChange e).atPrime w = z ^ w.relF (inc e) := by
  let q := v.asIdeal.absNorm
  have he : q = v.resPrime.val ^ v.f := v.absNorm_eq
  have hp := v.resPrime.property
  have hq : 1 < q := he.symm ▸ one_lt_pow₀ hp.one_lt v.f_pos.ne'
  let m := q ^ orderOf z - 1
  have hqd := one_lt_pow₀ hq hz.orderOf_pos.ne'
  have : NeZero m := ⟨(Nat.sub_pos_of_lt hqd).ne'⟩
  have hm : ¬ v.resPrime.val ∣ m := by
    have ha : v.resPrime.val ∣ q := he.symm ▸ dvd_pow_self _ v.f_pos.ne'
    intro hb
    exact hp.not_dvd_one ((Nat.dvd_add_right hb).mp
      ((Nat.sub_add_cancel hqd.le).symm ▸ dvd_pow ha hz.orderOf_pos.ne'))
  have ho := power_test hq hz.orderOf_pos _ (mod_frob v hm)
  obtain ⟨φ,hφ⟩ := exists_char_eq (modCyc m (arithFrob v)) (z := z)
    (by rw [ho,pow_orderOf_eq_one])
  refine ⟨cycChar K φ,(atPrime_cyc v φ hm).trans hφ,?_⟩
  rintro L _ e w hw
  have hm' : ¬w.resPrime.val ∣ m := by rwa [← hw, FinPlace.resPrime_comap] at hm

  have hr : modCyc m (arithFrob w) = modCyc m (arithFrob v) ^ w.relF (inc e) :=
    Units.ext (by rw [mod_frob w hm', Units.val_pow_eq_pow_val, mod_frob v hm, FinPlace.absNorm_relF hw,
      Nat.cast_pow])
  change (cycChar L φ).atPrime w = _
  rw [atPrime_cyc w φ hm', hr, map_pow, hφ]

end Arith.CFT

end OAI.NumberTheory.Transcendence
