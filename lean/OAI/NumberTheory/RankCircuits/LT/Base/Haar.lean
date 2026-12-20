module
public import OAI.NumberTheory.RankCircuits.LT.Base.Product
import OAI.Algebra.Order.MultiplicationBounds

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
namespace Ade
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

open scoped Pointwise

private def rest (K : Type) [Field K] [NumberField K] (r : Row) : AddSubgroup (Ade K) where
  carrier := {x | x r = 0}
  add_mem' := by intro x y hx hy; exact (add_apply ..).trans (by rw [hx,hy,add_zero])
  zero_mem' := zero_apply _
  neg_mem' := by intro x hx; exact (neg_apply ..).trans (by rw [hx,neg_zero])

private local instance : LocallyCompactSpace (rest K r) :=
  (show IsClosed (rest K r : Set (Ade K)) from
    isClosed_eq (continuous_ap _) continuous_const).locallyCompactSpace

private lemma rest_zero (x : rest K r) : x.val r = 0 := x.property

private def join (r : Row) : ContinuousAddEquiv (B K r × rest K r) (Ade K) where
  toFun x := send r x.1 + x.2.val
  invFun y := (y r, ⟨y - send r (y r), (sub_apply ..).trans (by simp)⟩)
  left_inv x := by simp [rest_zero]
  right_inv y := by simp
  map_add' _ _ := by simp [add_add_add_comm]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma smul_join (x b : B K r) (t : rest K r) :
    post r x * join r (b,t) = join r (x*b,t) := by
  change post r x * (send r b + t.val) = send r (x*b) + t.val
  ext q : 1
  by_cases h : q = r
  · subst q; simp [rest_zero]
  simp [post_apply_of_ne h, send_apply_of_ne h]

private lemma delta_post (x : (B K r)ˣ) :
    (distribHaarChar (Ade K) (postU r x) : ℝ) = x.val.mass := by
  let μ : Measure (B K r) := addHaar
  let ν : Measure (rest K r) := addHaar
  let ρ := (μ.prod ν).map (join r)
  have : SecondCountableTopology (rest K r) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  have : IsAddHaarMeasure ρ :=
    (join r).toAddEquiv.isAddHaarMeasure_map _ (join r).continuous (join r).symm.continuous
  obtain ⟨s,hs,hs'⟩ := exists_compact_mem_nhds (0 : B K r)
  obtain ⟨t,ht,ht'⟩ := exists_compact_mem_nhds (0 : rest K r)
  have box (a) : ρ (join r '' (a ×ˢ t)) = μ a * ν t := by
    have e : MeasurableEmbedding (join (K:=K) r) :=
      (join r).toHomeomorph.measurableEmbedding
    rw [show ρ = _ from rfl, e.map_apply, Set.preimage_image_eq _ e.injective, prod_prod]
  have move : postU r x • (join r '' (s ×ˢ t)) =
      join r '' (((x.val * ·) '' s) ×ˢ t) := by
    ext
    constructor
    · rintro ⟨_,⟨⟨b,y⟩,⟨hb,hy⟩,rfl⟩,rfl⟩
      exact ⟨(x.val*b,y), ⟨⟨_,hb,rfl⟩,hy⟩, (smul_join ..).symm⟩
    · rintro ⟨⟨_,y⟩,⟨⟨b,hb,rfl⟩,hy⟩,rfl⟩
      exact ⟨_,⟨(b,y),⟨hb,hy⟩,rfl⟩, smul_join ..⟩
  have e := distribHaarChar_mul ρ (postU r x) (join r '' (s ×ˢ t))
  rw [move, box, box, B.measure_mul μ x.isUnit, mul_assoc] at e
  apply (ENNReal.ofReal_eq_ofReal_iff (by positivity) (B.mass_nonneg _)).mp
  rw [ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.mul_left_inj
    (mul_ne_zero (μ.measure_pos_of_mem_nhds hs').ne' (ν.measure_pos_of_mem_nhds ht').ne')
    (ENNReal.mul_lt_top hs.measure_lt_top ht.measure_lt_top).ne).mp e

/-- A convenient additive compact neighborhood (also stable under multiplication). -/
@[expose] def box (K : Type) [Field K] [NumberField K] : Set (Ade K) :=
  {x | ∀ r, x r ∈ Metric.closedBall 0 1}

lemma box_compact : IsCompact (box K) :=
  compact_box _ (fun _ => isCompact_closedBall ..)
    (cofinite_row.mpr (Eventually.of_forall (by simp [Metric.mem_closedBall])))

lemma box_mem : box K ∈ 𝓝 (0 : Ade K) :=
  rip.box_mem (fun r => by simpa using Metric.closedBall_mem_nhds (0 : B K r) one_pos)
    (cofinite_row.mpr (Eventually.of_forall fun _ => B.int_ball.le))

lemma box_iff {x : Ade K} : x ∈ box K ↔ ∀ r, ‖x r‖ ≤ 1 := by
  simp [box, Metric.mem_closedBall]

lemma box_mul {x y : Ade K} (hx : x ∈ box K) (hy : y ∈ box K) : x*y ∈ box K := by
  rw [box_iff] at *
  intro r
  rw [mul_apply]
  exact (norm_mul_le _ _).trans (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (hx _) (norm_nonneg _) (hy _))

private lemma delta_box (x : (Ade K)ˣ) (hx : x.val ∈ box K) (hi : x⁻¹.val ∈ box K) :
    distribHaarChar (Ade K) x = 1 := by
  have e : x • box K = box K :=
    Set.Subset.antisymm (by rintro _ ⟨_,hy,rfl⟩; exact box_mul hx hy)
      (fun _ hy => ⟨_, box_mul hi hy, smul_inv_smul x _⟩)
  exact distribHaarChar_eq_of_measure_smul_eq_mul
    (addHaar.measure_pos_of_mem_nhds box_mem).ne' box_compact.measure_lt_top.ne (by simp [e])

lemma head_getU_post (r : Row) (x : (B K r)ˣ) : getU r (postU r x) = x :=
  Units.ext (post_apply _)

lemma head_getU_post_of_ne {q : Row} (h : q ≠ r) (x : (B K r)ˣ) :
    getU q (postU r x) = 1 :=
  Units.ext (post_apply_of_ne h _)

lemma getU_prod_post (x : ∀ r, (B K r)ˣ) (s : Finset Row) (r : Row) :
    getU r (∏ q ∈ s, postU q (x q)) = if r ∈ s then x r else 1 := by
  rw [map_prod]
  split
  · rename_i hr
    rw [Finset.prod_eq_single_of_mem r hr (fun _ _ h => head_getU_post_of_ne h.symm _), head_getU_post]
  · rename_i hr
    exact Finset.prod_eq_one fun _ h => head_getU_post_of_ne (by rintro rfl; contradiction) _

lemma delta (x : (Ade K)ˣ) : (distribHaarChar (Ade K) x : ℝ) = mass x := by
  have h := eventually_cofinite.mp (lateU x)
  obtain ⟨s,e,ha,hs⟩ := ((mass_head x).and ((eventually_finset_mem_atTop none).and
    (eventually_ge_atTop h.toFinset))).exists
  let y := ∏ r ∈ s, postU r (getU r x)
  let z := x / y
  have hz (r : Row) : ‖(getU r z).val‖ ≤ 1 ∧ ‖(getU r z)⁻¹.val‖ ≤ 1 := by
    rw [show z = x / y from rfl, map_div, show getU r y = _ from getU_prod_post _ _ _]
    split
    · simp
    · rename_i hr
      have hi : getU r x ∈ B.intU K r := by
        by_contra he; exact hr (hs (h.mem_toFinset.mpr he))
      cases r
      · contradiction
      simpa [B.mem_intU] using hi
  have hd := delta_box z (box_iff.mpr fun r => (hz r).1) (box_iff.mpr fun r => (hz r).2)
  rw [e]
  nth_rw 1 [show x = z*y from (div_mul_cancel ..).symm]
  rw [map_mul, hd, one_mul, show y = (∏ r ∈ s, _) from rfl, map_prod, NNReal.coe_prod]
  exact Finset.prod_congr rfl (fun _ _ => delta_post _)

variable (μ : Measure (Ade K)) [IsAddHaarMeasure μ]

lemma measure_smul (x : (Ade K)ˣ) (s : Set (Ade K)) :
    μ (x • s) = ENNReal.ofReal (mass x) * μ s := by
  rw [← distribHaarChar_mul, ← delta, ENNReal.ofReal_coe_nnreal]

lemma measure_mul (x : (Ade K)ˣ) (s : Set (Ade K)) :
    μ ((x.val * ·) '' s) = ENNReal.ofReal (mass x) * μ s :=
  measure_smul μ x s

lemma map_mul_measure (x : (Ade K)ˣ) :
    μ.map (x.val * ·) = ENNReal.ofReal ((mass x)⁻¹) • μ := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.smul_apply, smul_eq_mul, ← mass_inv,
    ← measure_smul]
  exact congrArg μ (Set.preimage_smul x s)
