module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Height
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Cost
import OAI.NumberTheory.Transcendence.Arith.Geometry.MinimaBasic

/-! # Successive minima and their sum

For systems of tests as in Global. The sum estimate
is the Arith Minkowski result plus computation of gauge determinant cost,
which is linear in time plus bounded thanks to the greedy algorithm.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d e : Type}

open Gauge

variable [Fintype d] [Fintype e]

private lemma exists_of_center {F G : ℝ → ℝ} {a b c : ℝ}
    (h : ∀ t, 0 ≤ t → F t - (c + G t) ∈ Set.Icc a b) :
    ∃ C : ℝ, ∀ t, 0 ≤ t → |F t - G t| ≤ C := by
  refine ⟨max (-(a+c)) (b+c), fun t ht => ?_⟩
  obtain ⟨h1,h2⟩ := h t ht
  rw [abs_le]
  constructor
  · linarith [le_max_left (-(a+c)) (b+c)]
  · linarith [le_max_right (-(a+c)) (b+c)]

lemma Tests.Spans.logDet_cost [DecidableEq d]
    {v : Place K} {A : Tests K v.Completion (d → K)} (h : A.Spans) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      |logDet v (A.mag t) (Pi.basisFun K d) - A.cost * t| ≤ C := by
  obtain ⟨r,hr⟩ := h.exists_optimal' (finrank_fintype_fun_eq_card (η := d) K).symm
  let b := Pi.basisFun K d
  let f := A.row ∘ r
  have hd : (evalMatrix f b).det ≠ 0 := by
    have hli : LinearIndependent v.Completion (A.sub r).matrix.row :=
      (A.sub r).matrix_li_iff.mpr hr.isBasis.2
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_rows_iff_isUnit]
    exact hli
  obtain ⟨c,hc⟩ := hr.pulls.mag_bound
  have main (t) (ht : 0 ≤ t) :=
    (h.isGauge t).logDet_weighted b f hd (fun i => A.wt (r i) * t) c
      (fun x i => A.norm_le t (r i) x)
      (fun x u hu hx => (hc t ht x).trans (mul_le_mul_of_nonneg_left
        (Tests.mag_le hu.le (fun i => by
           rw [← le_inv_mul_iff₀ (exp_pos _), ← exp_neg]
           exact hx i)) (exp_pos _).le))
  simp_rw [← Finset.sum_mul, hr.sum_eq] at main
  exact exists_of_center main


namespace TestSystem

variable (A : TestSystem S d)

/-- The combinatorial cost is the linear coefficient in the gauge
determinant cost. -/
lemma gauge_cost :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → |Gauge.cost (A.mag t) - A.cost ⊤ * t| ≤ C := by
  choose c hc using fun v => (A.spans v).logDet_cost
  refine ⟨∑ v, v.val.weight * c v, fun t ht => ?_⟩
  let b := Pi.basisFun K d
  have hu (v : Place K) (hv : v ∉ S) : logDet v (A.mag t v) b = 0 := by
    have hn : ¬ IsArch v := fun h => hv (S.mem_of_isInf h)
    rw [A.mag_unmarked t hv]
    refine le_antisymm (logDet_sup_le_zero v) ?_
    have hl := le_logDet_sup (ι := d) v
    rw [arch_eq_zero hn, mul_zero, neg_zero] at hl
    exact hl
  rw [(A.good t).cost_eq b, S.mean_eq_sum hu, cost_top, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [mul_assoc, ← mul_sub, abs_mul, abs_of_pos v.val.weight_pos, mag_marked]
  exact mul_le_mul_of_nonneg_left (hc v t ht) v.val.weight_pos.le

/-- Shared rounding budget for all systems for S. -/
lemma rounds (S : Marks K) (d : Type) [Fintype d] :
    ∃ E, ∀ (A : TestSystem S d) t, Rounds (A.mag t) E := by
  obtain ⟨E,_,_,h⟩ := exists_roundBudget _ S.finite_set
  refine ⟨E, fun A t => h _ (A.mag_nonneg t) ?_⟩
  intro v hv _ x
  rw [A.mag_unmarked t hv]
  exact sup_mem_value v x

/-! ## The minimum functions -/

variable (t : ℝ)

omit [Fintype d] in
lemma low_eq : A.low t = lowSpan K Set.univ (A.ht t) := by
  funext r
  simp [low, lowSpan]

omit [Fintype d] in
lemma minimum_eq : A.minimum t = Arith.minimum K Set.univ (A.ht t) := by
  funext i
  rw [minimum, Arith.minimum, low_eq]

omit [Fintype d] in
lemma minHeight_eq : minHeight (A.mag t) = A.minimum t := (A.minimum_eq t).symm

variable [MinkowskiLaws.{0,0}]

lemma discrete : DiscreteCost K Set.univ (A.ht t) :=
  MinkowskiLaws.discrete (A.good t)

lemma minimum_le_iff {i : ℕ} (hi : i < Fintype.card d) {r : ℝ} :
    A.minimum t i ≤ r ↔ i < finrank K (A.low t r) := by
  rw [minimum_eq, low_eq]
  exact (A.discrete t).minimum_le_iff (by rwa [finrank_fintype_fun_eq_card])

lemma minimum_le {r i} (h : i < finrank K (A.low t r)) : A.minimum t i ≤ r := by
  rw [minimum_eq]
  rw [low_eq] at h
  exact (A.discrete t).minimum_le h

lemma lt_finrank {i : ℕ} (hi : i < Fintype.card d) :
    i < finrank K (A.low t (A.minimum t i)) :=
  (A.minimum_le_iff t hi).mp le_rfl

lemma attained (i) (hi : i < Fintype.card d) :
    IsLeast {r | i < finrank K (A.low t r)} (A.minimum t i) :=
  ⟨A.lt_finrank t hi, fun _ h => A.minimum_le t h⟩
lemma shortest {x} (hx : x ≠ 0) : A.minimum t 0 ≤ A.ht t x := by
  rw [minimum_eq]
  exact (A.discrete t).minimum_zero_le trivial hx

lemma exists_min_vector {i : ℕ} (hi : i < Fintype.card d) :
    ∃ x, x ≠ 0 ∧ A.ht t x = A.minimum t i := by
  rw [minimum_eq]
  obtain ⟨x,_,hx⟩ := (A.discrete t).exists_eq (i := i) (by rwa [finrank_fintype_fun_eq_card])
  exact ⟨x,hx⟩

lemma minimum_mono :
    MonotoneOn (A.minimum t) (Set.Iio (Fintype.card d)) :=
  fun _ _ _ hj hij => A.minimum_le t (hij.trans_lt (A.lt_finrank t hj))

lemma realizes : ∃ b, A.Realizes t b := by
  obtain ⟨b,_,hb⟩ := (A.discrete t).exists_basis (finrank_fintype_fun_eq_card K)
  refine ⟨b, fun i => ?_⟩
  rw [minimum_eq, hb]

lemma minimizing (e : d ≃ Fin (Fintype.card d)) : ∃ b, A.Minimizes t e b := by
  obtain ⟨b,hb⟩ := A.realizes t
  refine ⟨b.reindex e.symm, fun i => ?_⟩
  rw [Basis.reindex_apply, Equiv.symm_symm, hb]

/-- Dimension via count of slopes (instantaneous). -/
lemma low_dim (r) :
    finrank K (A.low t r) = numSlopesLE (Fintype.card d) (A.minimum t) r := by
  have h := (A.discrete t).range_filter r
  rw [finrank_fintype_fun_eq_card] at h
  rw [numSlopesLE, minimum_eq, h, Finset.card_range, low_eq]

lemma Realizes.low {A : TestSystem S d} {t b} (h : A.Realizes t b) (r) :
    A.low t r = Submodule.span K (b '' {i | A.minimum t i.val ≤ r}) := by
  rw [low_eq, minimum_eq]
  exact (A.discrete t).lowSpan_eq b (fun _ => trivial)
    (fun i => by rw [h, minimum_eq]) r

/-- Representative lemma with constant uniform even in the tests. -/
lemma uniform_representative (S : Marks K) (d : Type) [Fintype d] :
    ∃ C : ℝ, ∀ (A : TestSystem S d) (t : ℝ) (x : d → K),
      ∃ c : K, c ≠ 0 ∧ c • x ∈ ball (A.mag t) (A.ht t x + C) := by
  obtain ⟨E,hE⟩ := rounds S d
  refine ⟨fieldLoss K + mean E, fun A t x => ?_⟩
  rw [← add_assoc]
  exact MinkowskiLaws.represent (A.good t) (hE A t) x

lemma representative : ∃ C : ℝ, ∀ (t : ℝ) (x : d → K), x ≠ 0 →
    ∃ c : K, c ≠ 0 ∧
      (∀ v : Place K, v.IsInf → A.mag t v (c • x) ≤ exp (A.ht t x + C)) ∧
      (∀ v : Place K, ¬ v.IsInf → A.mag t v (c • x) ≤ 1) := by
  obtain ⟨C,hC⟩ := uniform_representative S d
  refine ⟨C, fun t x _ => ?_⟩
  obtain ⟨c,hc,h⟩ := hC A t x
  refine ⟨c,hc, fun v hv => ?_, fun v hv => ?_⟩ <;> simpa [arch, hv] using h v

/-- Sum of minima formula. -/
lemma minsum :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      |ordinate (A.minimum t) (Fintype.card d) - A.cost ⊤ * t| ≤ C := by
  obtain ⟨C,hC⟩ := A.gauge_cost
  obtain ⟨E,hE⟩ := rounds S d
  refine ⟨(Fintype.card d : ℝ) * loss (Fintype.card d) E + C, fun t ht =>
    (abs_sub_le _ (Gauge.cost (A.mag t)) _).trans (add_le_add ?_ (hC t ht))⟩
  have h := MinkowskiLaws.sum_minHeight (A.good t) (hE A t)
  rw [finrank_fintype_fun_eq_card, minHeight_eq] at h
  rw [ordinate, abs_of_nonneg h.1]
  exact h.2

/-! ## Comparison, restriction -/

lemma minimum_le_add {A B : TestSystem S d} {t u C}
    (h : ∀ x, x ≠ 0 → A.ht t x ≤ B.ht u x + C)
    {i} (hi : i < Fintype.card d) :
    A.minimum t i ≤ B.minimum u i + C := by
  rw [minimum_eq, minimum_eq]
  exact (A.discrete t).minimum_le_add (B.discrete u) (fun x _ => h x)
    (by rwa [finrank_fintype_fun_eq_card])

lemma minimum_lip : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t u i, i < Fintype.card d → |A.minimum t i - A.minimum u i| ≤ C * |t - u| := by
  obtain ⟨C,hC,h⟩ := A.ht_lip
  refine ⟨C,hC,fun t u i hi => ?_⟩
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  refine ⟨minimum_le_add (fun x _ => h t u x) hi, ?_⟩
  rw [abs_sub_comm]
  exact minimum_le_add (fun x _ => h u t x) hi

lemma minimum_linear : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℝ, 1 ≤ t → ∀ i < Fintype.card d, |A.minimum t i| ≤ C * t := by
  obtain ⟨C,hC,h⟩ := A.minimum_lip
  obtain ⟨D,hD⟩ := (Set.finite_range
    fun i : Fin (Fintype.card d) => |A.minimum 0 i.val|).bddAbove
  refine ⟨C + |D|, add_nonneg hC (abs_nonneg _), fun t ht i hi => ?_⟩
  have hi0 : |A.minimum 0 i| ≤ D := hD ⟨⟨i,hi⟩,rfl⟩
  rw [add_mul]
  specialize h t 0 i hi
  rw [sub_zero, abs_of_nonneg (zero_le_one.trans ht)] at h
  exact (by simpa only [sub_add_cancel] using abs_add_le (A.minimum t i - A.minimum 0 i) (A.minimum 0 i) :
    |A.minimum t i| ≤ |A.minimum t i - A.minimum 0 i| + |A.minimum 0 i|).trans (add_le_add h
    ((hi0.trans (le_abs_self D)).trans (le_mul_of_one_le_right (abs_nonneg _) ht)))

lemma Pulls.minimum_le_add {A : TestSystem S d} {B : TestSystem S e} {f}
    (h : A.Pulls B f) (hf : Function.Injective f) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ i < Fintype.card d,
      B.minimum t i ≤ A.minimum t i + C := by
  obtain ⟨C,hC⟩ := h.ht_le
  refine ⟨C,fun t ht i hi => B.minimum_le t ((A.lt_finrank t hi).trans_le ?_)⟩
  rw [(Submodule.equivMapOfInjective f hf _).finrank_eq]
  refine Submodule.finrank_mono (low_map_le fun x hx hle =>
    mem_low ((hC t ht x hx).trans (add_le_add hle le_rfl)))

variable (U : Submodule K (d → K))

/-- Coordinates for a subspace. -/
def incl : (Fin (finrank K U) → K) →ₗ[K] (d → K) :=
  U.subtype.comp (finBasis K U).equivFun.symm.toLinearMap

section
omit [MinkowskiLaws.{0,0}]

lemma incl_injective : Function.Injective (incl U) :=
  U.subtype_injective.comp (finBasis K U).equivFun.symm.injective

lemma range_incl : LinearMap.range (incl U) = U := by
  rw [incl, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]

def restrict : TestSystem S (Fin (finrank K U)) :=
  A.comp (incl U) (incl_injective U)

lemma cost_restrict : (A.restrict U).cost ⊤ = A.cost U := by
  rw [restrict, cost_comp_top, range_incl]

lemma DefinedOver.restrict {A : TestSystem S d} {E} (h : A.DefinedOver E)
    (U : Submodule K (d → K)) : (A.restrict U).DefinedOver E := h.comp _ _

lemma pulls_incl : (A.restrict U).Pulls A (incl U) := A.pulls_comp _ _

lemma restrict_ht_le :
    ∃ C : ℝ, ∀ t x, x ≠ 0 → (A.restrict U).ht t x ≤ A.ht t (incl U x) + C := by
  obtain ⟨g,hg⟩ := (incl U).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (incl_injective U))
  have hgi (x) : g (incl U x) = x := LinearMap.congr_fun hg x
  obtain ⟨C,hC⟩ := A.ht_map_le (A.restrict U) g
    (fun _ y => incl U (g y) = y) (fun v => ⟨0,fun t y hy => by
      rw [exp_zero, one_mul]
      change (A.test v).mag t (incl U (g y)) ≤ _
      rw [hy]⟩)
  refine ⟨C,fun t x hx => ?_⟩
  specialize hC t (incl U x)
  rw [hgi] at hC
  exact hC rfl hx

lemma low_le_map_restrict :
    ∃ C : ℝ, ∀ t r, A.low t r ≤ U →
      A.low t r ≤ ((A.restrict U).low t (r + C)).map (incl U) := by
  obtain ⟨C,hC⟩ := A.restrict_ht_le U
  refine ⟨C, fun t r h => low_le fun x hx hle => ?_⟩
  have hxU := h (mem_low hle)
  rw [← range_incl U] at hxU
  obtain ⟨y,rfl⟩ := hxU
  have hy : y ≠ 0 := by rintro rfl; exact hx (map_zero _)
  exact ⟨y, mem_low ((hC t y hy).trans (add_le_add hle le_rfl)), rfl⟩

end

/-- Low subspace full iff thresholds passed. -/
lemma low_top {r} (h : ∀ i < Fintype.card d, A.minimum t i ≤ r) :
    A.low t r = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
  rw [finrank_fintype_fun_eq_card]
  by_contra! hc
  exact lt_irrefl _ ((A.minimum_le_iff t hc).mp (h _ hc))

lemma minimum_le_restrict :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ i < finrank K U,
      A.minimum t i ≤ (A.restrict U).minimum t i + C := by
  simpa only [Fintype.card_fin] using (A.pulls_incl U).minimum_le_add (incl_injective U)

lemma restrict_minimum_le :
    ∃ C : ℝ, ∀ t i, i < Fintype.card d → A.low t (A.minimum t i) ≤ U →
      (A.restrict U).minimum t i ≤ A.minimum t i + C := by
  obtain ⟨C,hC⟩ := A.low_le_map_restrict U
  refine ⟨C,fun t i hi h => (A.restrict U).minimum_le t ?_⟩
  exact (A.lt_finrank t hi).trans_le ((Submodule.finrank_mono (hC _ _ h)).trans
    (Submodule.finrank_map_le ..))

end TestSystem
end OAI.NumberTheory.Transcendence.CurvePeriods
