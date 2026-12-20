module

public import OAI.NumberTheory.ShaFiniteness.Activation.Tally

@[expose] public section
namespace OAI.NumberTheory.ShaFiniteness.Activation
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory

universe u
variable {L : Type u} [RankLat L] {ι : Type} [Fintype ι]

lemma grade_glue [LinearOrder ι] (b : Blocks L ι) {T : L → L} (hT : Embed 1 T)
    (hpres : ∀ i, T (b.block i) ≤ b.mask (Set.Iic i))
    {X : ι → L} (hs : ∀ i, b.Split (X i)) (hx : ∀ i, T (X i) = X i) :
    b.grade (T (b.glue X)) = b.glue X := by
  have mask (s) (h : IsLowerSet s) : T (b.mask s) = b.mask s := by
    apply eq_of_len_eq _ ((hT.len_eq _).trans (one_mul _))
    -- show by finite sup
    classical
    have H (r : Finset ι) (hr : (r : Set ι) ⊆ s) : T (b.mask r) ≤ b.mask s := by
      induction r using Finset.induction_on with
      | empty => simp [hT.bot]
      | @insert i r _ ih =>
        rw [Finset.coe_insert] at *
        rw [← Set.singleton_union, b.mask_union, b.mask_singleton, hT.sup]
        exact sup_le ((hpres i).trans (b.mono_mask fun j hj => h hj (hr (Set.mem_insert ..))))
          (ih (Set.subset_insert _ _ |>.trans hr))
    simpa using H s.toFinset (by simp)
  symm
  apply eq_of_len_eq
  · apply b.glue_le
    intro i
    refine le_trans ?_ (inf_le_right (a := b.block i))
    rw [b.block_inf_grade]
    refine le_inf inf_le_left ?_
    calc
      _ ≤ b.mask (Set.Iic i) ⊓ X i :=
        inf_le_inf_right _ (b.block_le_mask (Set.mem_Iic.mpr le_rfl))
      _ = T (b.mask (Set.Iic i) ⊓ X i) := by rw [hT.inf, hx, mask _ (isLowerSet_Iic _)]
      _ ≤ T (b.mask (Set.Iio i) ⊔ b.glue X) := by
        apply hT.mono
        rw [b.mask_inf_split (hs i)]
        refine iSup₂_le fun j hj => ?_
        rcases (Set.mem_Iic.mp hj).eq_or_lt with rfl|hlt
        · exact le_sup_of_le_right (le_iSup_of_le j le_rfl)
        · exact le_sup_of_le_left (inf_le_of_left_le (b.block_le_mask hlt))
      _ = _ := by rw [hT.sup, mask _ (isLowerSet_Iio _)]
  · rw [b.len_grade, hT.len_eq, one_mul]

variable [FlagTheory.{u}] {b : Blocks L ι} {D : Set L} {f : L → ℝ} {x : F L}

lemma sum_deficit_shift (hsep : b.Separates D f)
    (hx : SimpleOn D x) (hs : b.Fits x)
    (hperm : ∀ t i j, f (b.block i ⊓ cut x t) ≤ f (b.block j ⊓ cut x t)) (s : ι → ℝ) (t : ℝ) :
    ∑ i, deficit f (cut (shift x (s i)) t) =
      Fintype.card ι * deficit f (cut (b.add x s) t) := by
  simp only [deficit, cut_shift, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_sub, b.cut_add, hsep.glue_eq (fun i => hx.mem (t - s i))]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsep.eq_sum (hx.mem _) (hs _), ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun j _ => le_antisymm (hperm ..) (hperm ..)

lemma tally_extract [LinearOrder ι] [Nonempty ι]
    (hf : GoodCost D f) (hsep : b.Separates D f)
    (hx : SimpleOn D x) (hs : b.Fits x)
    (hperm : ∀ t i j, f (b.block i ⊓ cut x t) ≤ f (b.block j ⊓ cut x t))
    {T : L → L} (hT : Embed 1 T) (hD : Set.MapsTo T D D)
    (hpres : ∀ i, T (b.block i) ≤ b.mask (Set.Iic i)) (hfix : ∀ t, T (cut x t) = cut x t)
    (s : ι → ℝ) (a c a' c' : ℝ) (S : Finset ι)
    (hmany : Fintype.card ι ≤ 64 * S.card)
    (hsmall : ∀ i ∈ S, a' ≤ a + s i ∧ c + s i ≤ c') :
    tally (deficit f) x a c ≤ 64 * tally (deficit f) (pushF T (b.add x s)) a' c' := by
  have hxs := b.simpleOn_add hsep.base hsep.block_mem hx s
  have hb := hxs.push hT.toPush hD (Y := F L)
  have hsum : (∑ i, tally (deficit f) (shift x (s i)) a' c') =
      Fintype.card ι * tally (deficit f) (b.add x s) a' c' := by
    unfold tally
    rw [← integral_finsetSum _ fun i _ => (hx.simple.shift _).integrableOn _,
      ← integral_const_mul]
    simp_rw [sum_deficit_shift hsep hx hs hperm]
  have hle : S.card * tally (deficit f) x a c ≤
      Fintype.card ι * tally (deficit f) (b.add x s) a' c' := by
    rw [← hsum, ← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ S)
      (fun i _ _ => tally_nonneg fun t => hf.nonneg _ ((hx.shift _).mem t)))
    intro i hi
    rw [tally_shift]
    exact tally_sub_le hx.simple (fun t => hf.nonneg _ (hx.mem t))
      (sub_le_iff_le_add.mpr (hsmall i hi).1) (le_sub_iff_add_le.mpr (hsmall i hi).2)
  refine le_trans (b := 64 * tally (deficit f) (b.add x s) a' c') ?_
    (mul_le_mul_of_nonneg_left (tally_mono hxs.simple hb.simple ?_) (by norm_num))
  · apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card ι : ℝ) by exact_mod_cast Fintype.card_pos)
    have hmany' : (Fintype.card ι : ℝ) ≤ 64 * S.card := by exact_mod_cast hmany
    refine (mul_le_mul_of_nonneg_right hmany'
      (tally_nonneg fun t => hf.nonneg _ (hx.mem t))).trans ?_
    rw [mul_assoc, mul_left_comm (Fintype.card ι : ℝ)]
    gcongr
  · intro t _
    have hd := hsep.grade_le (hb.mem t)
    rw [hT.toPush.cut_push, b.cut_add, grade_glue b hT hpres (fun _ => hs _) (fun _ => hfix _)] at hd
    rw [hT.toPush.cut_push, b.cut_add]
    exact sub_le_sub_right hd _

end OAI.NumberTheory.ShaFiniteness.Activation
