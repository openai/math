module

public import OAI.NumberTheory.ShaFiniteness.Flags.Product
public import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-!
# Flags on product lattices

They amount to families of flags. The geometry is componentwise,
and extensive observables add with the weights.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.WProd

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory
open scoped unitInterval ENNReal

variable {ι : Type*} [Fintype ι] {L : ι → Type*} [∀ i, RankLat (L i)]
variable {w : ι → {r : ℝ // 0 < r}}

lemma push_eval (i : ι) : Push (w i).1⁻¹ (fun U : WProd L w => U i) where
  nonneg := inv_nonneg.mpr (w i).2.le
  bot := rfl
  top := rfl
  gap_le U V := by
    rw [le_inv_mul_iff₀ (w i).2, gap_eq]
    exact Finset.single_le_sum (fun j _ => mul_nonneg (w j).2.le (gap_nonneg ..))
      (Finset.mem_univ i)

lemma tailLen_eq (x : ℝ → WProd L w) (t : ℝ) :
    tailLen x t = ∑ i, (w i).1 * tailLen (fun u => x u i) t := by
  simp only [tailLen, len_eq, total_eq, mul_sub, Finset.sum_sub_distrib]
  split <;> simp

lemma isFil_iff (x : ℝ → WProd L w) : IsFil x ↔ ∀ i, IsFil fun t => x t i := by
  refine ⟨fun h i => (push_eval i).isFil h, fun h =>
    ⟨fun _ _ e i => (h i).anti e,
     fun t => tendsto_iff.mpr fun i => (h i).left t, ?_⟩⟩
  simp_rw [tailLen_eq, Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => ?_
  simpa only [mul_left_comm (w i).1] using (h i).tail.const_mul (w i).1

variable [∀ i, FTh (L i)] [FTh (WProd L w)]

def get (x : F (WProd L w)) (i : ι) : F (L i) := pushF (fun U => U i) x

def join (x : ∀ i, F (L i)) : F (WProd L w) :=
  assemble _ fun t => mk fun i => cut (x i) t

lemma cut_get (x : F (WProd L w)) (i : ι) (t : ℝ) :
    cut (get x i) t = cut x t i :=
  (push_eval (w := w) (L := L) i).cut_push (X := F (WProd L w)) (Y := F (L i)) x t

lemma cut_join (x : ∀ i, F (L i)) (t : ℝ) :
    cut (join (w := w) x) t = mk fun i => cut (x i) t :=
  congrFun (cut_assemble ((isFil_iff _).mpr fun i => isFil_cut (x i))) t

@[simp] lemma get_join (x : ∀ i, F (L i)) : get (join (w := w) x) = x :=
  funext fun i => cut_ext fun t => by rw [cut_get, cut_join, mk_apply]

@[simp] lemma join_get (x : F (WProd L w)) : join (get x) = x := by
  apply cut_ext
  intro t
  rw [cut_join]
  apply WProd.ext
  exact fun i => cut_get x i t

variable (x y : F (WProd L w))

lemma le_get_iff : x ≤ y ↔ ∀ i, get x i ≤ get y i := by
  simp only [le_iff_cut, cut_get]
  exact forall_comm

lemma get_ext {x y : F (WProd L w)} (h : ∀ i, get x i = get y i) : x = y := by
  rw [← join_get x, ← join_get y, funext h]

def getIso : F (WProd L w) ≃o (∀ i, F (L i)) where
  toFun := get
  invFun := join
  left_inv := join_get
  right_inv := get_join
  map_rel_iff' := (le_get_iff ..).symm

@[simp] lemma get_zero (i : ι) : get (0 : F (WProd L w)) i = 0 :=
  (push_eval (w := w) (L := L) i).push_zero (X := F (WProd L w)) (Y := F (L i))
@[simp] lemma get_shift (s : ℝ) (i : ι) :
    get (shift x s) i = shift (get x i) s :=
  (push_eval (w := w) (L := L) i).push_shift (X := F (WProd L w)) (Y := F (L i)) ..
@[simp] lemma get_dil (s : ℝ) (i : ι) :
    get (dil s x) i = dil s (get x i) :=
  (push_eval (w := w) (L := L) i).push_dil (X := F (WProd L w)) (Y := F (L i)) ..

@[simp] lemma get_inf (i : ι) : get (x ⊓ y) i = get x i ⊓ get y i :=
  congrFun (getIso.map_inf x y) i
@[simp] lemma get_sup (i : ι) : get (x ⊔ y) i = get x i ⊔ get y i :=
  congrFun (getIso.map_sup x y) i

lemma len_get : len x = ∑ i, (w i).1 * len (get x i) := by
  rw [len_eq_cut]
  have : tailLen (cut x) = fun t => ∑ i, (w i).1 * tailLen (cut (get x i)) t := by
    ext t
    rw [tailLen_eq]
    simp only [tailLen, cut_get]
    rfl
  rw [this, integral_finsetSum _ fun i _ => (integrable_tail _).const_mul _]
  simp only [integral_const_mul, ← len_eq_cut]

lemma gap_get : gap x y = ∑ i, (w i).1 * gap (get x i) (get y i) := by
  rw [gap, len_get, len_get (x ⊓ y)]
  simp only [get_inf, gap, mul_sub, Finset.sum_sub_distrib]

lemma call_get (s : ℝ) :
    call x y s = ∑ i, (w i).1 * call (get x i) (get y i) s := by
  rw [call, gap_get]
  simp only [get_shift, call]

lemma displ_get :
    displ x y = ∑ i, ENNReal.ofReal (w i).1 • displ (get x i) (get y i) := by
  refine displ_unique (integrable_finsetSum_measure.mpr fun i _ =>
    (displ_int ..).smul_measure ENNReal.ofReal_ne_top) fun s => ?_
  rw [call_get, strike, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (w i).2.le,
      ← strike, displ_call]
  · intro i _
    exact (((displ_int ..).sub (integrable_const s)).sup
      (integrable_const 0)).smul_measure ENNReal.ofReal_ne_top

lemma dist_sq_get : dist x y ^ 2 = ∑ i, (w i).1 * dist (get x i) (get y i) ^ 2 := by
  rw [← displ_second (bt_tight x) (bt_tight y), displ_get, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (w i).2.le,
      displ_second (bt_tight _) (bt_tight _)]
  · exact fun i _ => (displ_sq ..).smul_measure ENNReal.ofReal_ne_top

lemma size_sq_get : size x ^ 2 = ∑ i, (w i).1 * size (get x i) ^ 2 := by
  simpa only [size, get_zero] using dist_sq_get x 0

lemma pair_get : pair x y = ∑ i, (w i).1 * pair (get x i) (get y i) := by
  rw [pair, dist_sq_get, size_sq_get x, size_sq_get y]
  simp only [pair, ← mul_div_assoc, mul_add, mul_sub, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]

lemma chord_eq (t : I) :
    chord x y t = join fun i => chord (get x i) (get y i) t := by
  symm
  apply eq_chord <;> rw [← sq_le_sq₀ dist_nonneg (mul_nonneg _ dist_nonneg)] <;>
    try exact t.2.1
  all_goals try exact sub_nonneg.mpr t.2.2
  all_goals
    rw [dist_sq_get, mul_pow, dist_sq_get x y, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [get_join]
  · rw [dist_chord_left, mul_pow, mul_left_comm]
  · rw [dist_chord_right, mul_pow, mul_left_comm]

@[simp] lemma get_chord (t : I) (i : ι) :
    get (chord x y t) i = chord (get x i) (get y i) t := by rw [chord_eq, get_join]

@[simp] lemma get_cadd (i : ι) :
    get (cadd x y) i = cadd (get x i) (get y i) := by simp [cadd_eq]

lemma continuous_get : Continuous (get (L := L) (w := w)) :=
  continuous_pi fun i => (push_eval (L := L) (w := w) i).continuous_push
    (X := F (WProd L w)) (Y := F (L i))

lemma continuous_join : Continuous (join (L := L) (w := w)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have h : Continuous fun y => dist (join (w := w) y) (join x) ^ 2 := by
    simp_rw [dist_sq_get, get_join]
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (((continuous_apply i).dist continuous_const).pow 2)
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simpa [Real.sqrt_sq dist_nonneg] using (h.sqrt.tendsto x)

end OAI.NumberTheory.ShaFiniteness.WProd
