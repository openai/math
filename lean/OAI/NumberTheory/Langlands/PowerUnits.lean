module

public import OAI.NumberTheory.Langlands.UnitFiltration
import OAI.NumberTheory.Langlands.ResRing
public import Mathlib.GroupTheory.Index
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Powers in a local field

Open mapping. In the nonarchimedean case, relative indices of unit
filtration and image of deep unit groups under powers.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands


open Filter Function
open scoped Topology

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]

theorem map_nhds_units_pow {n : ℕ} (hn : 0 < n) (x : Kˣ) :
    map (· ^ n) (𝓝 x) = 𝓝 (x ^ n) := by
  have hco : Units.val ∘ ((· ^ n) : Kˣ → _) = (· ^ n) ∘ Units.val :=
    funext fun _ => Units.val_pow_eq_pow_val _ _
  apply Filter.map_injective Units.isOpenEmbedding_val.injective
  rw [map_map, hco, ← map_map, Units.isOpenEmbedding_val.map_nhds_eq,
    Units.isOpenEmbedding_val.map_nhds_eq, Units.val_pow_eq_pow_val]
  exact (hasStrictDerivAt_pow n _).map_nhds_eq <|
    mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ x.ne_zero)

theorem isOpenMap_units_pow {n : ℕ} (hn : 0 < n) : IsOpenMap ((· ^ n) : Kˣ → _) :=
  isOpenMap_iff_nhds_le.mpr fun x => (map_nhds_units_pow K hn x).ge

variable [IsUltrametricDist K]

theorem mem_unitFiltration_iff_norm {m : ℕ} (hm : 0 < m) (x : Kˣ) :
    x ∈ unitFiltration K m ↔ ‖(x : K) - 1‖ ≤ ‖(uniformizer K : K)‖ ^ m := by
  rw [mem_unitFiltration_of_pos hm, ← ordRadius_ord ((x : K) - 1), ← ordRadius_natCast]
  exact (ordRadius_strictAnti K).le_iff_ge.symm

private theorem card_eq {A B C : Type} {f : C → A} {g : C → B}
    (hf : Surjective f) (hg : Surjective g) (h : ∀ x y, f x = f y ↔ g x = g y) :
    Nat.card A = Nat.card B := by
  refine Nat.card_congr (Equiv.ofBijective (g ∘ surjInv hf) ⟨?_, ?_⟩)
  · intro a b eq
    rw [← rightInverse_surjInv hf a, ← rightInverse_surjInv hf b, h]
    exact eq
  · rintro b
    obtain ⟨x, rfl⟩ := hg b
    exact ⟨f x, (h _ _).mp (rightInverse_surjInv hf _)⟩

theorem relIndex_unitFiltration {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (unitFiltration K (m+k)).relIndex (unitFiltration K m) = resCard K ^ k := by
  let U := unitFiltration K m
  let t := (uniformizer K : K)^m
  have ht0 : t ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  have ht : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have ht1 : ‖t‖ < 1 := by
    rw [show ‖t‖ = _ from norm_pow _ _]
    exact pow_lt_one₀ (norm_nonneg _) (norm_uniformizer_lt_one K) hm.ne'
  let c (x : U) : integers K := ⟨((x.val : K) - 1) / t, by
    rw [mem_integers, norm_div, div_le_one ht, show ‖t‖ = _ from norm_pow _ _]
    exact (mem_unitFiltration_iff_norm K hm _).mp x.prop⟩

  have hc : Surjective c := by
    intro z
    have hb : ‖((z : K) * t + 1) - 1‖ ≤ ‖t‖ := by
      rw [add_sub_cancel_right, norm_mul]
      exact mul_le_of_le_one_left ht.le z.prop
    let x := Units.mk0 _ (show (z : K) * t + 1 ≠ 0 from fun h => by
      rw [h, zero_sub, norm_neg, norm_one] at hb
      exact ht1.not_ge hb)
    have hx : x ∈ U := (mem_unitFiltration_iff_norm K hm x).mpr
      (hb.trans_eq (norm_pow _ _))
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    change (((z : K) * t + 1) - 1) / t = _
    rw [add_sub_cancel_right, mul_div_cancel_right₀ _ ht0]
  rw [Subgroup.relIndex, Subgroup.index_eq_card, ← ResRing.card K]
  refine card_eq QuotientGroup.mk_surjective ((integers.reduce_surjective K k).comp hc) ?_
  intro x y
  rw [QuotientGroup.eq_iff_div_mem, Subgroup.mem_subgroupOf,
    mem_unitFiltration_iff_norm K (Nat.add_pos_left hm k), comp_apply, comp_apply,
    integers.reduce_eq_iff_dist]
  change ‖(((x : Kˣ) / y : Kˣ) : K) - 1‖ ≤ _ ↔
    dist (((x.val : K) - 1) / t) (((y.val : K) - 1) / t) ≤ _
  rw [dist_eq_norm, ← sub_div, sub_sub_sub_cancel_right, norm_div, div_le_iff₀ ht,
    Units.val_div_eq_div_val, div_sub_one (Units.ne_zero _), norm_div, y.prop.1,
    div_one, show ‖t‖ = _ from norm_pow _ _, pow_add, mul_comm]

private theorem norm_pow_sub_one {n : ℕ} (hn : 0 < n) :
    ∀ᶠ x : Kˣ in 𝓝 (1 : Kˣ), ‖(x : K)^n - 1‖ = ‖(n : K)‖ * ‖(x : K) - 1‖ := by
  let f (x : Kˣ) := ∑ i ∈ Finset.range n, (x : K)^i
  have hne : (n : K) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : Continuous f := by fun_prop
  have h := IsUltrametricDist.isOpen_sphere (0 : K) (norm_ne_zero_iff.mpr hne)
  filter_upwards [hc.continuousAt.preimage_mem_nhds (h.mem_nhds (show f 1 ∈ _ by simp [f]))] with x hx
  rw [← geom_sum_mul, norm_mul,
    show ‖f x‖ = _ by simpa using (Metric.mem_sphere.mp hx)]

/-- On deep enough units, powers are bijective onto a possibly deeper group. -/
theorem power_deep_unitFiltration {n k : ℕ} (hn : 0 < n) (h : ord K n = k) :
    ∀ᶠ m : ℕ in atTop,
      Injective (fun x : unitFiltration K m => x ^ n) ∧
      (unitFiltration K m).map (powMonoidHom n) = unitFiltration K (m+k) := by
  have hrad : ‖(n : K)‖ = ‖(uniformizer K : K)‖^k := by
    rw [← ordRadius_ord, h, ordRadius_natCast]
  obtain ⟨j, -, hj⟩ := (nhds_basis_unitFiltration K).mem_iff.mp (norm_pow_sub_one K hn)

  have hmaps : (· ^ n) '' (unitFiltration K j : Set Kˣ) ∈ 𝓝 (1 : Kˣ) := by
    have H := map_nhds_units_pow K hn 1
    rw [one_pow] at H
    rw [← H]
    exact image_mem_map (unitFiltration_mem_nhds K j)
  obtain ⟨d, -, hd⟩ := (nhds_basis_unitFiltration K).mem_iff.mp hmaps
  have hp : 0 < ‖(n : K)‖ := norm_pos_iff.mpr (by exact_mod_cast hn.ne')
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop j, eventually_ge_atTop d]
    with m hm hmj hmd
  have incl := unitFiltration_antitone K hmj
  change ∀ ⦃x : Kˣ⦄, x ∈ unitFiltration K j →
    ‖(x : K)^n - 1‖ = ‖(n : K)‖ * ‖(x : K) - 1‖ at hj
  constructor
  · change Injective (powMonoidHom n)
    rw [injective_iff_map_eq_one]
    intro x hx
    have hx' : (x.val : K)^n = 1 := by
      rw [← Units.val_pow_eq_pow_val]
      exact congrArg (fun z => (z.val : K)) hx
    have H := hj (incl x.prop)
    rw [hx', sub_self, norm_zero, eq_comm, mul_eq_zero, or_iff_right hp.ne',
      norm_eq_zero, sub_eq_zero] at H
    exact Subtype.ext (Units.ext H)
  have hx {x : Kˣ} (hx : x ∈ unitFiltration K j) :
      x ^ n ∈ unitFiltration K (m+k) ↔ x ∈ unitFiltration K m := by
    rw [mem_unitFiltration_iff_norm K (by omega : 0 < m+k),
      mem_unitFiltration_iff_norm K hm, Units.val_pow_eq_pow_val, hj hx,
      add_comm, pow_add, ← hrad, mul_le_mul_iff_right₀ hp]
  ext y
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx', rfl⟩
    exact (hx (incl hx')).mpr hx'
  · intro hy
    obtain ⟨x, hx', rfl⟩ := hd (unitFiltration_antitone K (by omega : d ≤ m+k) hy)
    exact ⟨x, (hx hx').mp hy, rfl⟩

end OAI.NumberTheory.Langlands
