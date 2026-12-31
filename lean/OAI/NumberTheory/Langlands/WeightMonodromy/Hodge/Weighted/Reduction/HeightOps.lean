module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction.Signed
public import OAI.ArithmeticGeometry.Langlands.WeilHeightFacts.WeilHeightAPI
import OAI.NumberTheory.Langlands.FinPlace.OverPrime

/-!
# Closure properties of the height condition
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction

open ArithmeticGeometry.Langlands

open _root_.Filter Real WeilHeightFacts

variable {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K]
  {l : Filter (FinPlace F)} {f g : FinPlace F → K}

private theorem alg (E : IntermediateField ℚ K) (he : FiniteDimensional ℚ E)
    {x : K} (hx : x ∈ E) : IsAlgebraic ℚ x :=
  ((IsIntegral.map E.val
      (Algebra.IsIntegral.isIntegral (R:=ℚ) (⟨x,hx⟩ : E))).isAlgebraic)

theorem q2 (v : FinPlace F) : (2:ℝ) ≤ v.q := by
  exact_mod_cast v.p.property.two_le.trans v.p_le_q

theorem log2 (v : FinPlace F) : log 2 ≤ log v.q :=
  log_le_log (by norm_num) (q2 v)

theorem absorb {x : ℝ} (hx : 0 ≤ x) (v : FinPlace F) :
    x ≤ x / log 2 * log v.q := by
  have p := log_pos (show (1:ℝ) < 2 by norm_num)
  calc
    _ = x / log 2 * log 2 := (div_mul_cancel₀ x p.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (log2 v) (by positivity)

variable [WeilHeightFacts]

theorem fees : FeeFacts where
  zero _ _ := weilHeight_zero
  nonneg := weilHeight_nonneg
  step E he x y s hx hy hs := by
    have a := alg E he hx
    have b := alg E he hy
    have le : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    rcases hs with rfl|rfl
    · rw [one_mul]; linarith [weilHeight_add_le a b]
    · rw [neg_one_mul,add_comm (-x),← sub_eq_add_neg]
      linarith [weilHeight_sub_le b a]

open IntermediateField

theorem hc_const {x : K} (a : IsAlgebraic ℚ x) :
    HeightCondition (fun _ => x) l :=
  ⟨_,adjoin.finiteDimensional a.isIntegral,_,Eventually.of_forall fun v =>
    ⟨mem_adjoin_simple_self ℚ x,absorb (weilHeight_nonneg _) v⟩⟩

theorem hc_add (a : HeightCondition f l) (b : HeightCondition g l) :
    HeightCondition (fun v => f v + g v) l := by
  obtain ⟨E,_,A,h⟩ := a
  obtain ⟨D,_,B,k⟩ := b
  refine ⟨_,finiteDimensional_sup E D,A+B+1,?_⟩
  filter_upwards [h,k] with v hv kv
  refine ⟨add_mem (le_sup_left (b:=D) hv.1) (le_sup_right (a:=E) kv.1),?_⟩
  linarith [weilHeight_add_le (alg E ‹_› hv.1) (alg D ‹_› kv.1),hv.2,kv.2,log2 v]

theorem hc_mul (a : HeightCondition f l) (b : HeightCondition g l) :
    HeightCondition (fun v => f v * g v) l := by
  obtain ⟨E,_,A,h⟩ := a
  obtain ⟨D,_,B,k⟩ := b
  refine ⟨_,finiteDimensional_sup E D,A+B,?_⟩
  filter_upwards [h,k] with v hv kv
  refine ⟨mul_mem (le_sup_left (b:=D) hv.1) (le_sup_right (a:=E) kv.1),?_⟩
  linarith [weilHeight_mul_le (alg E ‹_› hv.1) (alg D ‹_› kv.1),hv.2,kv.2]

theorem hc_combine {ι : Type} [Fintype ι] {f : ι → FinPlace F → K} {w : ι → K}
    (h : ∀ i, HeightCondition (f i) l) (a : ∀ i, IsAlgebraic ℚ (w i)) :
    HeightCondition (fun v => ∑ i, w i * f i v) l := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact hc_const (isAlgebraic_zero)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact hc_add (hc_mul (hc_const (a i)) (h i)) ih

/-- Cancelling a norm factor uses the height of 1/q^n. -/
theorem hc_inv_p (n : ℕ) :
    HeightCondition (fun v => ((v.q : K)^n)⁻¹) l :=
  ⟨⊥,inferInstance,n,Eventually.of_forall fun v =>
    ⟨inv_mem (pow_mem (IntermediateField.natCast_mem _ _) _), by rw [weilHeight_inv,weilHeight_pow,weilHeight_natCast]⟩⟩

theorem hc_map {L : Type} [Field L] [CharZero L] (i : K →+* L) (h : HeightCondition f l) :
    HeightCondition (fun v => i (f v)) l := by
  obtain ⟨E,_,A,h⟩ := h
  refine ⟨_,(E.equivMap i.toRatAlgHom).toLinearEquiv.finiteDimensional, A,?_⟩
  filter_upwards [h] with v hv
  exact ⟨⟨_,hv.1,rfl⟩, by rw [weilHeight_map]; exact hv.2⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction
