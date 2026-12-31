module

public import OAI.NumberTheory.Langlands.AbovePrime
public import OAI.NumberTheory.Langlands.AdeleMap
public import OAI.NumberTheory.Langlands.AdeleModulus
public import OAI.NumberTheory.Langlands.PlacesFrobenius

import OAI.NumberTheory.Langlands.FinPlace.FrobOrder
import OAI.NumberTheory.Langlands.FinPlace.Absolute
import OAI.NumberTheory.Langlands.FinPlace.Indices

/-!
# The idèle supported at one finite prime with value p

Clock normalization and coordinates of Galois twists.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

namespace AbovePrime

open Analysis.Langlands

variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}
variable (v : AbovePrime E p)

/-- Value p in the units group of this completion. -/
def pUnit : v.val.Compˣ :=
  Units.mk0 p.val (Nat.cast_ne_zero.mpr p.property.ne_zero)

/-- The idèle supported at this slot with value p. -/
def atom : Idele E :=
  Idele.single v.val.toPlace v.pUnit

lemma time_atom (hv : v.val.ramIdx ℚ = 1) :
    (Idele.time E v.atom).toAdd = (v.val.inertiaDeg ℚ : ℝ) * Real.log p.val := by
  rw [atom, Idele.time_apply, Idele.modulus_single, negLogEquiv_apply,
    toAdd_ofAdd, modulusUnits_val, coe_modulus, FinPlace.absDegree_comp,
    ← FinPlace.ramIdx_rat, ← FinPlace.inertiaDeg_rat, hv, one_mul]
  have : ‖v.pUnit.val‖ = (p.val : ℝ)⁻¹ := by
    change ‖(p.val : v.val.Comp)‖ = _
    simpa only [v.property] using v.val.norm_p
  rw [this, Real.log_pow, Real.log_inv, mul_neg, neg_neg]

lemma map_atom (w : AbovePrime E p) (τ : Gal(E/ℚ)) (h : τ • v.val = w.val) :
    Idele.eval w.val.toPlace (Idele.map τ.toRingHom v.atom) = w.pUnit := by
  have : τ⁻¹ • w.val = v.val := by rw [← h, inv_smul_smul]
  have h' : w.val.toPlace.restrict τ.toRingHom = v.val.toPlace :=
    congrArg FinPlace.toPlace this
  rw [atom, Idele.eval_apply, Idele.map_apply _ h', Idele.single_same]
  ext1
  change Place.map _ h' p.val = _
  rw [map_natCast]
  rfl

lemma map_atom_of_ne (w : Place E) (τ : Gal(E/ℚ)) (h : τ • v.val.toPlace ≠ w) :
    Idele.eval w (Idele.map τ.toRingHom v.atom) = 1 := by
  have h' : w.restrict τ.toRingHom ≠ v.val.toPlace := by
    intro e
    change τ⁻¹ • w = _ at e
    exact h (by rw [← e, smul_inv_smul])
  rw [atom, Idele.eval_apply, Idele.map_apply _ rfl, Idele.single_of_ne h', map_one]

variable [IsGalois ℚ E]

lemma order_arFrob (hv : v.val.ramIdx ℚ = 1) :
    orderOf (v.val.arFrob ℚ) = v.val.inertiaDeg ℚ := by
  have hi : v.val.inertia ℚ = ⊥ :=
    Subgroup.card_eq_one.mp ((v.val.card_inertia ℚ).trans hv)
  have hd (n : ℕ) : orderOf (v.val.arFrob ℚ) ∣ n ↔ v.val.inertiaDeg ℚ ∣ n := by
    simpa [hi, Int.natCast_dvd_natCast, orderOf_dvd_iff_pow_eq_one] using v.val.arFrob_zpow_mem ℚ n
  exact Nat.dvd_antisymm ((hd _).mpr dvd_rfl) ((hd _).mp dvd_rfl)

lemma exists_pow (hv : v.val.ramIdx ℚ = 1) {τ : Gal(E/ℚ)} (hτ : τ • v.val = v.val) :
    ∃ k < v.val.inertiaDeg ℚ, v.val.arFrob ℚ ^ k = τ := by
  obtain ⟨z, hz⟩ := v.val.exists_zpow_arFrob ℚ ((v.val.mem_decomp τ).mpr hτ)
  have hi : v.val.inertia ℚ = ⊥ :=
    Subgroup.card_eq_one.mp ((v.val.card_inertia ℚ).trans hv)
  simp only [hi, Subgroup.mem_bot, zpow_neg, mul_inv_eq_one] at hz
  have hp : (0 : ℤ) < v.val.inertiaDeg ℚ := Int.natCast_pos.mpr (v.val.inertiaDeg_pos ℚ)
  have hn := Int.emod_nonneg z hp.ne'
  refine ⟨(z % ↑(v.val.inertiaDeg ℚ)).toNat, ?_, ?_⟩
  · rw [← Int.ofNat_lt, Int.toNat_of_nonneg hn]
    exact Int.emod_lt_of_pos z hp
  rw [← zpow_natCast, Int.toNat_of_nonneg hn,
      ← v.order_arFrob hv, zpow_mod_orderOf, ← hz]

end AbovePrime

lemma zpow_finset_sum {G : Type*} [CommGroup G] (x : G)
    {α : Type*} (s : Finset α) (n : α → ℤ) :
    x ^ ∑ a ∈ s, n a = ∏ a ∈ s, x ^ n a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, zpow_add, ih, Finset.prod_insert hi]

namespace AbovePrime

open Langlands

variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

/-- A complete Frobenius orbit when moving by one prime. -/
lemma eval_atom [IsGalois ℚ E] (w v : AbovePrime E p) (hv : v.val.ramIdx ℚ = 1)
    (n : Gal(E/ℚ) → ℤ) (σ : Gal(E/ℚ)) (h : σ • w.val = v.val) :
    Idele.eval v.val.toPlace (∏ τ, Idele.map τ.toRingHom w.atom ^ n τ) =
      v.pUnit ^ ∑ k ∈ Finset.range (v.val.inertiaDeg ℚ), n (v.val.arFrob ℚ ^ k * σ) := by
  rw [map_prod, zpow_finset_sum]
  symm
  refine Finset.prod_of_injOn (fun k => v.val.arFrob ℚ ^ k * σ) ?_
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · rw [Finset.coe_range, ← v.order_arFrob hv]
    exact fun _ ha _ hb e => pow_injOn_Iio_orderOf ha hb (mul_right_cancel e)
  · intro τ _ hτ
    rw [map_zpow, map_atom_of_ne, one_zpow]
    intro e
    have hm : (τ * σ⁻¹) • v.val = v.val := by
      rw [mul_smul, inv_smul_eq_iff.mpr h.symm]
      exact Place.finite.inj e
    obtain ⟨k, hk, he⟩ := v.exists_pow hv hm
    exact hτ ⟨k, Finset.mem_range.mpr hk, by dsimp only; rw [he, inv_mul_cancel_right]⟩
  · intro k _
    rw [map_zpow, w.map_atom v]
    rw [mul_smul, h, ← FinPlace.mem_decomp]
    exact (v.val.decomp ℚ).pow_mem (v.val.arFrob_mem ℚ) k


lemma map_atom_finite {q : Nat.Primes} (v : AbovePrime E p) (w : AbovePrime E q)
    (τ : Gal(E/ℚ)) (h : q ≠ p) :
    Idele.eval w.val.toPlace (Idele.map τ.toRingHom v.atom) = 1 := by
  refine map_atom_of_ne _ _ _ (fun e => h ?_)
  have t : τ • v.val = w.val := Place.finite.inj e
  rw [← w.property, ← t, FinPlace.smul_def, FinPlace.p_restrict, v.property]

lemma map_atom_infinite (v : AbovePrime E p) (w : NumberField.InfinitePlace E)
    (τ : Gal(E/ℚ)) :
    Idele.eval w.toPlace (Idele.map τ.toRingHom v.atom) = 1 :=
  map_atom_of_ne _ _ _ (by rw [Place.smul_finite]; exact nofun)
end AbovePrime
end OAI.NumberTheory.Langlands
