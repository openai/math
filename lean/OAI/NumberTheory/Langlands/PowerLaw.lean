module

public import OAI.NumberTheory.Langlands.UnitFiltration
public import OAI.GroupTheory.Langlands.Fredholm
import OAI.NumberTheory.Langlands.PowerUnits
import OAI.NumberTheory.Langlands.LocalFieldModulus
import OAI.NumberTheory.Langlands.LocalFieldArch
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.Group.Units

/-!
# Local power law

Compute the Fredholm ratio for positive powers on the multiplicative
group of a local field, an input to CFT here. Our normalized absolute
values give `n / modulus K n` for all fields, including archimedean.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open GroupTheory.Langlands.Fredholm Function

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]

section Nonarchimedean

variable [IsUltrametricDist K]

private theorem powQ_deeper (n : ℕ) {i j : ℕ} (h : i ≤ j) :
    powQ n (unitFiltration K j) = powQ n (unitFiltration K i) := by
  let H := (unitFiltration K j).subgroupOf (unitFiltration K i)
  have := H.quotient_finite_of_isOpen ((isOpen_unitFiltration K j).preimage continuous_subtype_val)
  have hi : H.index ≠ 0 := Nat.card_pos.ne'
  rw [← powQ_iso n (Subgroup.subgroupOfEquivOfLe (unitFiltration_antitone K h))]
  exact powQ_subgroup n hi

theorem powQ_unitFiltration {n : ℕ} (hn : 0 < n) (i : ℕ) :
    powQ n (unitFiltration K i) = (modulus K n : ℝ)⁻¹ := by
  have h0 : (n : K) ≠ 0 := by exact_mod_cast hn.ne'
  have h : 0 ≤ ordInt (n : K) := by
    rw [← WithTop.coe_nonneg, coe_ordInt h0, ord_nonneg]
    exact IsUltrametricDist.norm_natCast_le_one K n
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h
  have ho : ord K n = k := by rw [← coe_ordInt h0, hk]; norm_cast
  obtain ⟨m, ⟨hinj, hm⟩, hmi⟩ :=
    ((power_deep_unitFiltration K hn ho).and (Filter.eventually_gt_atTop i)).exists
  let U := unitFiltration K m
  rw [← powQ_deeper K n hmi.le, powQ]
  change ratio (powMonoidHom n (α := U)) = _
  change Injective (powMonoidHom n (α := U)) at hinj
  rw [ratio_injective hinj,
    index_of_sub U.subtype U.subtype_injective (powMonoidHom n) (powMonoidHom n) rfl,
    U.range_subtype, hm, relIndex_unitFiltration K ((Nat.zero_le i).trans_lt hmi),
    coe_modulus_eq_zpow h0, hk, zpow_neg, zpow_natCast, inv_inv, Nat.cast_pow]

private theorem powQ_nonarch {n : ℕ} (hn : 0 < n) :
    powQ n Kˣ = n / (modulus K n : ℝ) := by
  let U := unitFiltration K 0
  have he : U.subtype.range = (ordHom K).toMonoidHom.ker := by
    rw [U.range_subtype]
    ext x
    change _ ↔ ordInt (x : K) = 0
    rw [mem_unitFiltration_zero, ← WithTop.coe_eq_zero, coe_ordInt x.ne_zero, ord_eq_zero]
  rw [powQ_exact n U.subtype (ordHom K).toMonoidHom U.subtype_injective
      (ordHom_surjective K) he (.inr (by rw [powQ_int hn.ne']; positivity)),
    powQ_unitFiltration K hn, powQ_int hn.ne', div_eq_mul_inv, mul_comm]

end Nonarchimedean

private theorem powQ_real {n : ℕ} (hn : 0 < n) : powQ n ℝˣ = 1 := by
  let f : ℝˣ →* Multiplicative ℝ :=
    { toFun := fun x => .ofAdd (Real.log x)
      map_one' := congrArg Multiplicative.ofAdd Real.log_one
      map_mul' := fun x y => congrArg Multiplicative.ofAdd (Real.log_mul x.ne_zero y.ne_zero) }
  have hs : Surjective f := fun x =>
    ⟨Units.mk0 _ (Real.exp_ne_zero _), congrArg Multiplicative.ofAdd (Real.log_exp x.toAdd)⟩
  have : Finite f.ker := by
    apply Set.Finite.to_subtype
    refine ((Set.finite_singleton (-1)).insert 1).subset ?_
    rintro x hx
    have := (Real.log_eq_zero.mp hx).resolve_left x.ne_zero
    exact this.imp Units.ext Units.ext
  have hf : ratio f ≠ 0 := by
    rw [ratio_ne_zero, f.range_eq_top.mpr hs, Subgroup.index_top]
    exact ⟨one_ne_zero, Nat.card_pos.ne'⟩
  rw [powQ_isogeny n f hf]
  apply ratio_bijective
  change Bijective (fun x : ℝ => n • x)
  exact ⟨nsmul_right_injective hn.ne', fun x => ⟨x / n, by
    dsimp only
    rw [nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]⟩⟩

private theorem powQ_complex {n : ℕ} (hn : 0 < n) : powQ n ℂˣ = (n : ℝ)⁻¹ := by
  have : NeZero n := ⟨hn.ne'⟩
  have hs : Surjective (powMonoidHom n (α := ℂˣ)) := by
    intro x
    refine ⟨Units.mk0 _ (Complex.exp_ne_zero (Complex.log x / n)), Units.ext ?_⟩
    rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, ← Complex.exp_nat_mul,
      mul_div_cancel₀ _ (show (n : ℂ) ≠ 0 by exact_mod_cast hn.ne'), Complex.exp_log x.ne_zero]
  rw [powQ, ratio, MonoidHom.range_eq_top.mpr hs, Subgroup.index_top,
    show Nat.card (powMonoidHom n (α := ℂˣ)).ker = n from Complex.card_rootsOfUnity n,
    Nat.cast_one, one_div]

theorem powQ_local {n : ℕ} (hn : 0 < n) : powQ n Kˣ = n / (modulus K n : ℝ) := by
  rcases LocalFld.dichotomy K with h | h
  · rw [coe_modulus, IsArch.norm_nat]
    rcases absDegree_arch K with d | d
    · let e := RingEquiv.ofBijective (realHom K) ⟨(realHom K).injective, surjective_realHom d⟩
      rw [← powQ_iso n (Units.mapEquiv e.toMulEquiv), powQ_real hn, d, pow_one,
        div_self (by positivity)]
    · rw [powQ_iso n (Units.mapEquiv (archEmbEquiv d).toMulEquiv), powQ_complex hn, d,
        sq, ← div_div, div_self (by positivity), one_div]
  · exact powQ_nonarch K hn

end OAI.NumberTheory.Langlands
