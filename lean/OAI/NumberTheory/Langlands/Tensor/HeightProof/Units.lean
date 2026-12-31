module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Defs
import OAI.NumberTheory.Langlands.HeightInvariance

import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-! Existence of scalar normalizations by class finiteness and Dirichlet. -/

public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open Langlands

open _root_.NumberField
open scoped Classical

open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

private theorem single (v : FinPlace K) :
    ∃ x : K, x ≠ 0 ∧ v.toPlace.abv x < 1 ∧
      ∀ w : FinPlace K, w ≠ v → w.toPlace.abv x = 1 := by
  let I : (Ideal (𝓞 K))⁰ := ⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩
  let n := Fintype.card (ClassGroup (𝓞 K))
  have hn : n ≠ 0 := Fintype.card_ne_zero
  have hp : (v.asIdeal ^ n).IsPrincipal := by
    apply (ClassGroup.mk0_eq_one_iff (I^n).2).mp
    change ClassGroup.mk0 (I^n) = _
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨⟨x,hx⟩⟩ := hp
  change v.asIdeal^n = Ideal.span {x} at hx
  have ne : x ≠ 0 := by
    intro h
    rw [h, Ideal.span_singleton_eq_bot.mpr rfl] at hx
    exact pow_ne_zero n v.ne_bot hx
  have iff (w : FinPlace K) : w.toPlace.abv x < 1 ↔ v.asIdeal ≤ w.asIdeal := by
    rw [w.abv_int_lt_one_iff, ← Ideal.span_singleton_le_iff_mem, ← hx,
      Ideal.IsPrime.pow_le_iff hn]
  refine ⟨x,RingOfIntegers.coe_ne_zero_iff.mpr ne,(iff v).mpr le_rfl,
    fun w h => (w.abv_int_le_one x).eq_or_lt.resolve_right fun lt =>
      h (IsDedekindDomain.HeightOneSpectrum.ext
        (v.isMaximal.eq_of_le w.isMaximal.ne_top ((iff w).mp lt)).symm)⟩

private noncomputable def L (x : K) (v : Place K) : ℝ := Real.log (v.abv x)

private theorem L_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (v : Place K) :
    L (x*y) v = L x v + L y v := by
  unfold L
  rw [map_mul,Real.log_mul (v.abv.pos hx).ne' (v.abv.pos hy).ne']

private theorem adjust (v : FinPlace K) :
    ∃ B, ∀ a, ∃ x : K, x ≠ 0 ∧
      a + L x v.toPlace ∈ Set.Icc 0 B ∧
      ∀ w : FinPlace K, w ≠ v → L x w.toPlace = 0 := by
  obtain ⟨y,hy,hv,hw⟩ := single v
  let B := -Real.log (v.toPlace.abv y)
  have hB : 0 < B := neg_pos.mpr (Real.log_neg (v.toPlace.abv.pos hy) hv)
  refine ⟨B,fun a => ⟨y ^ ⌊a/B⌋,zpow_ne_zero _ hy,?_,fun w h => by simp [L,hw w h]⟩⟩
  rw [L,map_zpow₀,Real.log_zpow,show Real.log (v.toPlace.abv y) = -B from (neg_neg _).symm]
  constructor
  · linarith [(le_div_iff₀ hB).mp (Int.floor_le (a/B))]
  · linarith [(div_lt_iff₀ hB).mp (Int.lt_floor_add_one (a/B))]

private theorem finite_adjust (s : Finset (Place K)) :
    ∃ B, ∀ a : Place K → ℝ, ∃ x : K, x ≠ 0 ∧ ∀ v : FinPlace K,
      if v.toPlace ∈ s then a v.toPlace + L x v.toPlace ∈ Set.Icc 0 B
      else L x v.toPlace = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun a => ⟨1,by simp [L]⟩⟩
  | @insert w s _ ih =>
    cases w with
    | infinite => simpa [FinPlace.toPlace]
    | finite w =>
      obtain ⟨B,hB⟩ := ih
      obtain ⟨C,hC⟩ := adjust w
      refine ⟨max B C,fun a => ?_⟩
      obtain ⟨x,hx,h⟩ := hB a
      obtain ⟨y,hy,hw,hy'⟩ := hC (a w.toPlace + L x w.toPlace)
      refine ⟨x*y,mul_ne_zero hx hy,fun v => ?_⟩
      simp only [FinPlace.toPlace, Finset.mem_insert,Place.finite_inj,L_mul hx hy]
      by_cases e : v = w
      · subst v
        rw [ite_eq_left (Or.inl rfl), ← add_assoc]
        exact ⟨hw.1,hw.2.trans (le_max_right ..)⟩
      · specialize h v
        unfold FinPlace.toPlace at *
        rw [hy' v e,add_zero]
        simp only [e,false_or]
        split_ifs at h ⊢
        · exact ⟨h.1,h.2.trans (le_max_left ..)⟩
        · exact h

private theorem shift (v : InfinitePlace K) :
    ∃ x : K, x ≠ 0 ∧
      (∀ w : FinPlace K, L x w.toPlace = 0) ∧
      ∀ w : InfinitePlace K, w ≠ v → L x w.toPlace ≤ -1 := by
  obtain ⟨u,h⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit K v
  let x := algebraMap (𝓞 K) K u
  have hx : x ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero
  have finite (w : FinPlace K) : w.toPlace.abv x = 1 := by
    apply (w.abv_int_le_one u).eq_or_lt.resolve_right
    intro h
    exact (w.isMaximal.ne_top)
      (w.asIdeal.eq_top_of_isUnit_mem ((w.abv_int_lt_one_iff _).mp h) u.isUnit)
  obtain ⟨n,hn⟩ := exists_nat_ge ((Finset.univ.sup' Finset.univ_nonempty
    fun w : InfinitePlace K => -1 / L x w.toPlace))
  refine ⟨x^n,pow_ne_zero _ hx, fun w => by simp [L,finite],fun w hw => ?_⟩
  rw [L,map_pow,Real.log_pow]
  apply ((div_le_iff_of_neg (show L x w.toPlace < 0 from h w hw))).mp
  exact le_trans (Finset.le_sup' (f := fun w : InfinitePlace K => -1 / L x w.toPlace)
    (Finset.mem_univ _)) hn

private def Fixed (S : Stage K) (a : Place K → ℝ) (B : ℝ) (x : K) : Prop :=
  x ≠ 0 ∧ ∀ v : FinPlace K,
    if v.toPlace ∈ S.places then a v.toPlace + L x v.toPlace ∈ Set.Icc 0 B
    else L x v.toPlace = 0

variable {S : Stage K} {a : Place K → ℝ} {B : ℝ} {x : K}

private theorem outside (h : Fixed S a B x) (v : Place K) (hv : v ∉ S.places) :
    L x v = 0 :=
  match v with
  | .finite w => by simpa only [ite_eq_right hv] using h.2 w
  | .infinite w => (hv (S.arch w)).elim

private theorem exists_low (h : Fixed S a B x)
    (ha : ∑ v ∈ S.places, v.weight * a v ≤ 0) :
    ∃ w : InfinitePlace K, a w.toPlace + L x w.toPlace ≤ 0 := by
  by_contra! he
  have prod : ∑ v ∈ S.places, v.weight * L x v = 0 := by
    rw [← finsum_eq_sum_of_support_subset _]
    · exact Place.finsum_weight_log x
    · intro v hv
      contrapose! hv
      simp [outside h v hv]
  have pos : 0 < ∑ v ∈ S.places, v.weight * (a v + L x v) := by
    let w := Classical.ofNonempty (α := InfinitePlace K)
    refine Finset.sum_pos' (fun v hv => mul_nonneg v.weight_pos.le ?_)
      ⟨_,S.arch w,mul_pos (Place.weight_pos _) (he w)⟩
    cases v with
    | finite v =>
      have k := h.2 v
      rw [ite_eq_left hv] at k
      exact k.1
    | infinite => exact (he _).le
  simp only [mul_add,Finset.sum_add_distrib,prod,add_zero] at pos
  exact pos.not_ge ha

/-- A nonpositive total budget can be normalized to placewise
bounded error by one scalar, an S-unit. First shift at finite
places by generators of principal prime powers until the balances
are nonnegative but bounded. Now there is always an infinite
place with nonpositive balance (product formula).
Hence all balances can simultaneously be kept bounded above:
an excess at the maximum is impossible for a minimizer, by
shifting by a unit that decreases all infinite places but one. -/
theorem scalar (S : Stage K) :
    ∃ C, ∀ a : Place K → ℝ, (∑ v ∈ S.places, v.weight * a v) ≤ 0 →
      ∃ x : K, x ≠ 0 ∧ ∀ v : Place K,
        if v ∈ S.places then a v + Real.log (v.abv x) ≤ C
        else Real.log (v.abv x) = 0 := by
  obtain ⟨B,hB⟩ := finite_adjust S.places
  choose u hu fin inf using fun v : InfinitePlace K => shift v
  obtain ⟨D,hD⟩ := (Set.finite_range (fun v => L (u v) v.toPlace)).bddAbove
  let C := max B D
  refine ⟨C,fun a ha => ?_⟩
  let P (n : ℕ) := ∃ x, Fixed S a B x ∧
    ∀ w : InfinitePlace K, a w.toPlace + L x w.toPlace ≤ C+n
  have ex : ∃ n, P n := by
    obtain ⟨x,h⟩ := hB a
    obtain ⟨b,hb⟩ := (Set.finite_range (fun v : InfinitePlace K =>
      a v.toPlace + L x v.toPlace)).bddAbove
    obtain ⟨n,hn⟩ := exists_nat_ge (b-C)
    exact ⟨n,x,h,fun w => le_trans (hb (Set.mem_range_self w)) (by linarith)⟩
  obtain ⟨x,h,k⟩ := Nat.find_spec ex
  cases e : Nat.find ex with
  | zero =>
    simp only [e,Nat.cast_zero,add_zero] at k
    refine ⟨x,h.1,fun v => ?_⟩
    split
    · cases v with
      | finite v =>
        have t := h.2 v
        rw [ite_eq_left ‹_›] at t
        exact t.2.trans (le_max_left ..)
      | infinite => exact k _
    · exact outside h v ‹_›
  | succ n =>
    simp only [e,Nat.cast_add,Nat.cast_one] at k
    exfalso
    apply Nat.find_min ex (m := n) (by omega)
    obtain ⟨v,hv⟩ := exists_low h ha
    refine ⟨x * u v,⟨mul_ne_zero h.1 (hu _),fun w => ?_⟩,fun w => ?_⟩
    · simpa only [L_mul h.1 (hu v), fin, add_zero] using h.2 w
    · rw [L_mul h.1 (hu v)]
      rcases eq_or_ne w v with rfl|ne
      · linarith [show L (u w) w.toPlace ≤ C from
          le_trans (hD (Set.mem_range_self w)) (le_max_right ..)]
      · linarith [k w,inf v w ne]

end OAI.NumberTheory.Langlands.Tensor.HeightProof
