module

public import OAI.NumberTheory.Langlands.FinPlace.Relative
public import Mathlib.RingTheory.Frobenius

import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.FieldTheory.Galois.IsGaloisGroup

/-!
# Inertia and arithmetic Frobenius
-/

public noncomputable section

open NumberField IsDedekindDomain
open scoped Pointwise

namespace OAI.NumberTheory.Langlands
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace FinPlace

variable (K) (w : FinPlace L)

/-- Inertia subgroup. -/
@[expose] def inertia : Subgroup Gal(L/K) :=
  w.asIdeal.inertia Gal(L/K)

omit [NumberField K] in
lemma inertia_le_decomp : w.inertia K ≤ w.decomp K := by
  rw [decomp_eq]
  exact Ideal.inertia_le_stabilizer _

variable [IsGalois K L]

lemma card_inertia : Nat.card (w.inertia K) = w.ramIdx K := by
  let v := w.restrict (algebraMap K L)
  have := (liesOver_iff (v := v) (w := w)).mpr rfl
  rw [inertia, Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal]
  exact Ideal.ramificationIdxIn_eq_ramificationIdx _ _ Gal(L/K)

lemma card_decomp : Nat.card (w.decomp K) = w.ramIdx K * w.inertiaDeg K := by
  let v := w.restrict (algebraMap K L)
  have := (liesOver_iff (v := v) (w := w)).mpr rfl
  rw [decomp_eq, Ideal.card_stabilizer_eq_card_inertia_mul_finrank v.asIdeal,
    ← card_inertia]
  rfl

/-- A lift of arithmetic Frobenius (`x ↦ x^q`).

Chosen using Mathlib's `arithFrobAt`, in particular conjugate at places
over a fixed `v`, even in the ramified case. -/
def arFrob : Gal(L/K) :=
  arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal

lemma isArithFrobAt : IsArithFrobAt (𝓞 K) (w.arFrob K) w.asIdeal :=
  .arithFrobAt _ _ _

lemma arFrob_mem : w.arFrob K ∈ w.decomp K := by
  rw [decomp_eq]
  exact (w.isArithFrobAt K).mem_stabilizer

variable {K w} {v : FinPlace K} {w' : FinPlace L}

lemma arFrob_mod (h : w.restrict (algebraMap K L) = v) (x : 𝓞 L) :
    w.arFrob K • x - x ^ v.q ∈ w.asIdeal := by
  subst v
  rw [q, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact w.isArithFrobAt K x

lemma exists_smul_eq
    (h : w.restrict (algebraMap K L) = w'.restrict (algebraMap K L)) :
    ∃ σ : Gal(L/K), σ • w = w' := by
  have : Algebra.IsInvariant (𝓞 K) (𝓞 L) Gal(L/K) := inferInstance
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K)
    w.asIdeal w'.asIdeal (congrArg HeightOneSpectrum.asIdeal h)
  refine ⟨σ, HeightOneSpectrum.asIdeal_injective ?_⟩
  rw [asIdeal_smul, ← hσ]

lemma isConj_arFrob
    (h : w.restrict (algebraMap K L) = w'.restrict (algebraMap K L)) :
    IsConj (w.arFrob K) (w'.arFrob K) :=
  isConj_arithFrobAt _ _ _ _ (congrArg HeightOneSpectrum.asIdeal h)

lemma unram_iff (h : w.restrict (algebraMap K L) = v) :
    v.Unram L ↔ w.ramIdx K = 1 := by
  refine ⟨fun hu => hu _ h, fun hu z hz => ?_⟩
  obtain ⟨σ, rfl⟩ := exists_smul_eq (h.trans hz.symm)
  rwa [ramIdx_smul]

lemma unram_iff_inertia (h : w.restrict (algebraMap K L) = v) :
    v.Unram L ↔ w.inertia K = ⊥ := by
  rw [unram_iff h, ← card_inertia, Subgroup.card_eq_one]

lemma arFrob_unique (hr : w.ramIdx K = 1) {σ : Gal(L/K)}
    (hσ : IsArithFrobAt (𝓞 K) σ w.asIdeal) :
    σ = w.arFrob K := by
  have h : σ * (w.arFrob K)⁻¹ ∈ w.inertia K :=
    IsArithFrobAt.mul_inv_mem_inertia hσ (w.isArithFrobAt K)
  rw [← card_inertia, Subgroup.card_eq_one] at hr
  rwa [hr, Subgroup.mem_bot, mul_inv_eq_one] at h

lemma arFrob_smul (hr : w.ramIdx K = 1) (σ : Gal(L/K)) :
    (σ • w).arFrob K = σ * w.arFrob K * σ⁻¹ := by
  symm
  apply arFrob_unique (by rwa [ramIdx_smul])
  rw [asIdeal_smul]
  exact IsArithFrobAt.conj (w.isArithFrobAt K) _

end FinPlace

lemma Place.exists_smul_eq [IsGalois K L] {w w' : Place L}
    (h : w.restrict (algebraMap K L) = w'.restrict (algebraMap K L)) :
    ∃ σ : Gal(L/K), σ • w = w' := by
  cases w <;> cases w'
  · obtain ⟨σ, rfl⟩ := FinPlace.exists_smul_eq (finite.inj h)
    exact ⟨σ, rfl⟩
  · cases h
  · cases h
  · obtain ⟨σ, rfl⟩ := InfinitePlace.exists_smul_eq_of_comap_eq (infinite.inj h)
    exact ⟨σ, rfl⟩

end OAI.NumberTheory.Langlands
