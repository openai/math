module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.CriterionResponse

/-!
# Suppressing the anomaly by reduction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular
open scoped MatrixGroups

namespace Classicality
open EisensteinSeries CongruenceSubgroup

namespace Rigidity
open Filter

open LaurentSeries

/-- Denominator support. -/
private def away (c : ℤ) : Subring ℂ where
  carrier := {x | ∃ (n : ℕ) (z : ℤ), x * c^n = z}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨0,1,by simp⟩
  neg_mem' := by
    rintro x ⟨n,z,h⟩
    exact ⟨n,-z,by rw [neg_mul, h, Int.cast_neg]⟩
  add_mem' := by
    rintro x y ⟨n,z,h⟩ ⟨m,w,g⟩
    exact ⟨n+m,z*c^m+w*c^n, by push_cast; rw [← h, ← g, pow_add]; ring⟩
  mul_mem' := by
    rintro x y ⟨n,z,h⟩ ⟨m,w,g⟩
    exact ⟨n+m,z*w,by rw [Int.cast_mul, ← h, ← g, pow_add]; ring⟩

private theorem embed_integral {f} (h : f ∈ integral) (i : ℤ) :
    ∃ z : ℤ, ↑z = (embed f).coeff i := by
  change ∃ z : ℤ, ↑z = (f : LField).coeff i
  rw [PowerSeries.coeff_coe]
  split
  · exact ⟨0, Int.cast_zero⟩
  · exact mem_integral.mp h _

private theorem quotient_away {f g} (hf : f ∈ integral) (hg : g ∈ integral) (hne : g ≠ 0) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ i, (-embed f / embed g).coeff i ∈ away c := by
  have hne' := (map_ne_zero_iff embed embed_injective).mpr hne
  obtain ⟨c,hc⟩ := embed_integral hg (embed g).order
  have ne : (c:ℂ) ≠ 0 := hc.symm ▸ HahnSeries.coeff_order_eq_zero.not.mpr hne'
  refine ⟨c, Int.cast_ne_zero.mp ne, ?_⟩
  let φ := (away c).subtype
  have lift (x) (h : x ∈ integral) := (hasOrder_order (embed x)).exists_mapHom (f := φ) (by
    intro i
    obtain ⟨z,hz⟩ := embed_integral h i
    exact ⟨⟨z,intCast_mem _ _⟩,hz⟩)
  obtain ⟨g',ord,eg⟩ := lift g hg
  obtain ⟨f',-,ef⟩ := lift f hf
  have u : IsUnit g' := by
    apply ord.isUnit
    exact IsUnit.of_mul_eq_one ⟨(c:ℂ)⁻¹, 1, 1, by simp [ne]⟩ (Subtype.ext (by
      change φ (g'.coeff _) * (c:ℂ)⁻¹ = 1
      rw [← coeff_mapHom, eg, ← hc, mul_inv_cancel₀ ne]))
  have eq : mapHom φ (-f' * u.unit⁻¹) = -embed f / embed g := by
    rw [eq_div_iff hne', ← eg, ← map_mul, mul_assoc]
    simp [ef]
  intro i
  rw [← eq, coeff_mapHom]
  exact Subtype.property _

private theorem primes : Tendsto (fun l : Nat.Primes => l.val) cofinite atTop :=
  Nat.cofinite_eq_atTop ▸ Subtype.val_injective.tendsto_cofinite

private theorem large {x : ℤ} (h : x ≠ 0) :
    ∀ᶠ l : Nat.Primes in cofinite, ¬(l.val:ℤ) ∣ x := by
  filter_upwards [primes.eventually (eventually_gt_atTop x.natAbs)] with l hl
  rw [Int.natCast_dvd]
  exact Nat.not_dvd_of_pos_of_lt (by omega) hl

private theorem away_zero {c : ℤ} (hc : c ≠ 0) {x} (hx : x ∈ away c)
    (h : ∀ᶠ l : Nat.Primes in cofinite, ∃ y ∈ away c, x = l.val * y) :
    x = 0 := by
  obtain ⟨n,z,hz⟩ := hx
  by_contra hne
  have zne : z ≠ 0 := Int.cast_ne_zero.mp (hz ▸
    mul_ne_zero hne (pow_ne_zero _ (Int.cast_ne_zero.mpr hc)))
  obtain ⟨l,a,d,y,⟨m,w,hw⟩,he⟩ := ((large hc).and ((large zne).and h)).exists
  have dv : (l.val:ℤ) ∣ z*c^m := by
    refine ⟨w*c^n, Int.cast_injective (α := ℂ) ?_⟩
    push_cast
    rw [← hz, ← hw, he]
    ring
  have pr : Prime (l.val:ℤ) := Nat.prime_iff_prime_int.mp l.prop
  exact a (pr.dvd_of_dvd_pow ((pr.dvd_or_dvd dv).resolve_left d))

private theorem anomaly_zero (g : LField)
    {c : ℤ} (hc : c ≠ 0) (hint : ∀ i, g.coeff i ∈ away c)
    {t : Nat.Primes → ℂ}
    (h : ∀ᶠ l : Nat.Primes in cofinite, Euler l.toPNat (t l) 1 g)
    (ht : ∀ᶠ l : Nat.Primes in cofinite, t l ≠ 1 + l.val) :
    g = 0 := by
  simp only [euler_iff, one_mul] at h
  ext n
  rw [HahnSeries.coeff_zero]
  by_cases hn : n = 0
  · subst n
    obtain ⟨l,e,ne⟩ := (h.and ht).exists
    specialize e 0
    rw [coeff_expand, ite_eq_left (dvd_zero _), Int.zero_ediv, mul_zero] at e
    rw [← one_add_mul] at e
    by_contra he
    exact ne (mul_right_cancel₀ he e)
  apply (mul_self_eq_zero (a := g.coeff n)).mp
  refine away_zero hc (mul_mem (hint n) (hint n)) ?_
  filter_upwards [h, large hn] with l e nd
  have u := e n
  rw [coeff_expand_of_not_dvd _ _ nd, zero_add] at u
  have v := e (l.toPNat * n)
  rw [coeff_expand_mul] at v
  refine ⟨_, sub_mem
    (mul_mem (hint (l.toPNat * n)) (hint (l.toPNat * n)))
    (mul_mem (hint n) (hint (l.toPNat * (l.toPNat * n)))), ?_⟩
  rw [show l.val = (l.toPNat:ℕ) from rfl]
  linear_combination (g.coeff (l.toPNat*n)) * u - (g.coeff n) * v

theorem Relation.eliminate {f : Series} {k} (P : Relation f k) (hmin : P.Minimal)
    (hint : f ∈ integral) (hone : f.coeff 1 = 1)
    (growth : (fun n => f.coeff n) =o[atTop] (fun n : ℕ => (n : ℝ)))
    {t} (h : Recurs (fun n => f.coeff n) t 1) :
    ¬ P.Has .anomaly := by
  intro ha
  have dne := P.gradient_ne hmin P.has_target
  have ne : P.response ≠ 0 := by
    have u {x} : embed x ≠ 0 ↔ x ≠ 0 := map_ne_zero_iff embed embed_injective
    exact div_ne_zero (neg_ne_zero.mpr (u.mpr (P.gradient_ne hmin ha))) (u.mpr dne)
  obtain ⟨c,hc,ok⟩ := quotient_away (P.gradient_integral hint .anomaly)
    (P.gradient_integral hint .target) dne
  refine ne (anomaly_zero _ hc ok
    ((euler_of_recurs h).mono fun l hl => P.euler_response hmin _ (t l) hl) ?_)
  filter_upwards [h, primes.eventually (growth.bound one_pos)] with l e g ht
  specialize e 1
  rw [hone, ht, mul_one, mul_one, ite_eq_right l.prop.not_dvd_one, mul_zero, add_zero] at e
  rw [← e, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add] at g
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at g
  norm_num at g

end Rigidity
end Classicality
end OAI.NumberTheory.Transcendence.Modularity
