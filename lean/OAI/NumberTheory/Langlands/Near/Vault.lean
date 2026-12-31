module

public import OAI.NumberTheory.Langlands.Near.Floe
import OAI.NumberTheory.Langlands.Near.Patch

/-!
# Glacier descent and bounded traces
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands

open FF

variable [Theory] {p : ℕ} [Fact p.Prime] (I : Region) [I.IsBounded]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  {S : Samples (summitBase p) H}

variable [Estimates]

private lemma almost (hi : ¬ I.plus) (pu : Purity S) (U : Levels H) :
    ∃ f ∈ slab I S U, ‖f‖ ≤ 2 ∧ ‖(∑ i, deck (rep U i) f) - 1‖ < 1 := by
  obtain ⟨r,re,ro⟩ := exists_between (err_small p)
  obtain ⟨t,te,to',gap⟩ := ice_gap p I ((err_pos p).trans re).le ro
  have tp := (err_pos p).trans_le te
  obtain ⟨v,vo,vm⟩ := exists_between (lt_min one_lt_two ((one_lt_inv₀ tp).mpr to'))
  obtain ⟨d,b,dp,d1,bi,bv⟩ := ice_inv_near p I hi vo
  obtain ⟨x,hx,xd⟩ := pu.wintry_trace U dp d1 re ro
  refine ⟨b • block I x,(slab ..).smul_mem (block_slab I hx) _,?_,?_⟩
  · exact (norm_smul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (block_le ..)).trans (bv.trans (lt_min_iff.mp vm).1.le))
  rw [← (level_slab ((slab ..).smul_mem (block_slab I hx) b)).base_rep]
  apply LT.lt.trans_le' _ (b := ‖b‖ * t)
  · rw [map_smul]
    refine Row.bound' fun z => ?_
    rw [Row.sub_apply,Row.one_apply,base_apply,Row.smul_apply,smul_eq_mul,
      sumAt_apply,← bi,← mul_sub]
    refine (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact NA.sub_trans_le ((norm_sub_rev ..).trans_le ((ice_sums I _ _).trans te))
      (gap _ _ (xd z.1))
  · rw [← lt_div_iff₀ tp, one_div]
    exact bv.trans_lt (lt_min_iff.mp vm).2

variable [WittData]

lemma slab_trace (hi : ¬ I.plus) (pu : Purity S) (U : Levels H) :
    ∃ f ∈ slab I S U, ‖f‖ ≤ 2 ∧ ∑ i, deck (rep U i) f = 1 := by
  obtain ⟨f,hf,tf,d⟩ := almost I hi pu U
  obtain ⟨z,hz,iz,_,tz,_⟩ := patch norm_one.le (shelf p I H).toSubring
    (closed_shelf ..) (trace_slab hf) d
  have hz' : z ∈ shelf p I H := hz
  refine ⟨z*f,mul_mem (shelf_slab I S U hz') hf,(small_mul tz).trans tf,?_⟩
  simpa only [map_mul,deck_shelf hz',Finset.mul_sum] using iz

theorem Purity.safe (hi : ¬ I.plus) (pu : Purity S) : Safe I S where
  trace U := by
    obtain ⟨f,hf,tf,e⟩ := slab_trace I hi pu U
    exact ⟨f,slab_glacier I S U hf,tf,level_slab hf,e⟩
  fixed {f} hf inv := by
    refine (closed_shelf ..).closure_subset (Metric.mem_closure_iff.mpr fun ε e => ?_)
    obtain ⟨U,g,hg,d⟩ := approximate_slab hf (half_pos e)
    obtain ⟨z,hz,tz,tr⟩ := slab_trace I hi pu U
    refine ⟨_,trace_slab (mul_mem hz hg),?_⟩
    have eq : ∑ i, deck (rep U i) (z*f) = f := by
      simp only [map_mul,inv,← Finset.sum_mul,tr,one_mul]
    rw [dist_eq_norm,← eq,← Finset.sum_sub_distrib]
    refine NA.sum_lt e fun i _ => ?_
    rw [← map_sub,norm_deck,← mul_sub]
    refine (norm_mul_le ..).trans_lt
      ((mul_le_mul_of_nonneg_right tz (norm_nonneg _)).trans_lt ?_)
    rw [mul_comm]
    exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp d

end OAI.NumberTheory.Langlands.Near
