module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Rational

/-!
# Normalizing an idele by a positive rational

Every family of local units of the fields, integral units almost everywhere,
is a positive rational times an adelic integral unit, uniquely.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


lemma norm_prime_ne {p q : Primes} (h : p ≠ q) :
    ‖(p.val : ℚ_[q])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff, Nat.coprime_primes q.property p.property]
  exact fun e => h (Subtype.ext e.symm)

lemma exists_rat_norm (x : ∀ q : Primes, ℚ_[q]) (hne : ∀ q, x q ≠ 0)
    (hf : ∀ᶠ q : Primes in cofinite, ‖x q‖ = 1) :
    ∃ r : ℚ, 0 < r ∧ ∀ q : Primes, ‖(r : ℚ_[q])‖ = ‖x q‖ := by
  have hs : {q | ‖x q‖ ≠ 1}.Finite := hf
  refine ⟨∏ p ∈ hs.toFinset, (p.val : ℚ) ^ (x p).valuation,
    Finset.prod_pos (fun p _ => zpow_pos (by exact_mod_cast p.property.pos) _), ?_⟩
  intro q
  simp only [Rat.cast_prod, Rat.cast_zpow, Rat.cast_natCast, norm_prod, norm_zpow]
  have hq : ‖(q.val : ℚ_[q])‖ ^ (x q).valuation = ‖x q‖ := by
    rw [Padic.norm_p, Padic.norm_eq_zpow_neg_valuation (hne q), inv_zpow, zpow_neg]
  refine (Finset.prod_eq_single q ?_ ?_).trans hq
  · intro p _ h
    rw [norm_prime_ne h, one_zpow]
  · intro h
    rw [hq]
    simpa using h

lemma mem_range_kinUnit (q : Primes) (x : ℚ_[q]ˣ) :
    x ∈ (kinUnit q).range ↔ ‖(x : ℚ_[q])‖ = 1 := by
  constructor
  · rintro ⟨v,rfl⟩
    exact norm_kinUnit q v
  · intro h
    let y : ℤ_[q] := ⟨x,h.le⟩
    have u : IsUnit y := PadicInt.isUnit_iff.mpr h
    exact ⟨u.unit,Units.ext rfl⟩

/-- Map on field units. -/
def fieldUnit (q : Primes) : ℚˣ →* ℚ_[q]ˣ :=
  Units.map (Rat.castHom ℚ_[q])

@[simp] lemma val_fieldUnit (q : Primes) (r : ℚˣ) :
    (fieldUnit q r : ℚ_[q]) = (r : ℚ) := rfl

lemma exists_rat_factor (x : ∀ q : Primes, ℚ_[q]ˣ)
    (hf : ∀ᶠ q : Primes in cofinite, ‖(x q : ℚ_[q])‖ = 1) :
    ∃ r : ℚˣ, 0 < (r : ℚ) ∧ ∃ u : UnitHat, ∀ q,
      fieldUnit q r * kinUnit q (u q) = x q := by
  obtain ⟨r,hr,e⟩ := exists_rat_norm _ (fun q => (x q).ne_zero) hf
  let r' := Units.mk0 r hr.ne'
  refine ⟨r',hr,?_⟩
  have (q : Primes) : ∃ v, kinUnit q v = (fieldUnit q r')⁻¹ * x q := by
    apply (mem_range_kinUnit ..).mpr
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, val_fieldUnit, r', Units.val_mk0,
      norm_mul, norm_inv, e]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (x q).ne_zero)
  choose u hu using this
  exact ⟨u, fun q => by rw [hu, mul_inv_cancel_left]⟩

lemma rat_factor_unique {r s : ℚˣ} (hr : 0 < (r : ℚ)) (hs : 0 < (s : ℚ))
    {u v : UnitHat} (e : ∀ q, fieldUnit q r * kinUnit q (u q) =
      fieldUnit q s * kinUnit q (v q)) :
    r = s ∧ u = v := by
  have h (q : Primes) := congrArg (fun x : ℚ_[q]ˣ => ‖(x : ℚ_[q])‖) (e q)
  simp only [Units.val_mul, norm_mul, norm_kinUnit, val_fieldUnit, mul_one] at h
  have : r = s := by
    apply Units.ext
    rw [← div_eq_one_iff_eq s.ne_zero]
    apply pos_rat_unit _ (div_pos hr hs)
    intro q
    rw [Rat.cast_div, norm_div, h]
    exact div_self (norm_ne_zero_iff.mpr (by exact_mod_cast s.ne_zero))
  subst s
  exact ⟨rfl, funext fun q => kinUnit_injective q (mul_left_cancel (e q))⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
