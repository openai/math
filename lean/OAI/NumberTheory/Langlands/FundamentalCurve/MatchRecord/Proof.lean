module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord.API
public import OAI.NumberTheory.Langlands.Recording.Shear
import OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord.Merit
import OAI.NumberTheory.Langlands.Recording.Record.DriftAverage
import OAI.NumberTheory.Langlands.Recording.Record.DriftBinary
import OAI.NumberTheory.Langlands.Recording.RecordWire
import OAI.NumberTheory.Langlands.Recording.WireRepeat
import OAI.NumberTheory.Langlands.Recording.Grading
import OAI.NumberTheory.Langlands.LocalRecorder
import OAI.NumberTheory.Langlands.Recording.MatchProof
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.NormalizedLaw

/-!
# Match recording law

Uses the flex and shear theorems.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord

open Recording Gap
open Filter _root_.Topology

lemma filter_good {Z : Type} [Fintype Z]
    {w m b : Z → ℝ} {G : Set Z} {t B B' : ℝ} (ht : 0 ≤ t) (hb : 0 < B')
    (hw : ∀ z, 0 ≤ w z) (hs : ∑ z, w z = 1) (hm : ∀ z, m z ≤ 2)
    (hb2 : ∑ z, w z * b z ^ 2 ≤ B^2)
    (hg : ∀ z, 0 < w z → t ≤ m z → b z ≤ B' → z ∈ G) :
    ∑ z, w z * m z ≤ t + 2 * (B / B')^2 + 2 * ∑ z, G.indicator w z := by
  rw [div_pow]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hb2 (by positivity)) (by norm_num))) le_rfl)
  rw [← one_mul t, ← hs, Finset.sum_mul, Finset.sum_div,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  have hwz := hw z
  have ha : 0 ≤ w z * t := by positivity
  have hc : 0 ≤ 2 * (w z * (b z)^2 / B'^2) := by positivity
  have hu : w z * m z ≤ 2 * w z := by
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (hm z) hwz
  by_cases hz : z ∈ G
  · rw [Set.indicator_of_mem hz]; linarith
  rw [Set.indicator_of_notMem hz,mul_zero,add_zero]
  rcases hwz.eq_or_lt with e|e
  · simp [← e]
  rcases le_total (m z) t with h|h
  · exact (mul_le_mul_of_nonneg_left h hwz).trans (le_add_of_nonneg_right hc)
  have h' : B' ≤ b z := le_of_not_ge fun hb => hz (hg z e h hb)
  exact hu.trans ((mul_le_mul_of_nonneg_left
    ((le_div_iff₀ (by positivity : 0 < B'^2)).mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le h' _) hwz))
    (by norm_num)).trans (le_add_of_nonneg_left ha))

section

variable {I S K : Type} [Fintype I] [DecidableEq I] [Finite S] [Fintype K]
  {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [LengthComplete C] [TensorMeasured C]
  {A : Room (I × K) C} {P : A.PairLayers Bool} {M : Match I S} {X : S → C}
  {F : Score (Sb (bipro X))} {n : ℕ} {H H' ε : ℝ}

lemma upper (ha : A.Pos) (hp : ∀ i j, (P i j).Valid)
    (hf : Strong M F n H) (d : K → Bool) (hH' : 1 ≤ H') :
    ∑ z, weight M P X z * merit (outMatch M d z) (grade M P F z) n ≤
    1 / H' + 2 * (H / H')^2 + 2 * ∑ z, (good M P F d n H').indicator (weight M P X) z := by
  let := Fintype.ofFinite S
  have gr := Record.grading X (rep M K) (Both.ordered (rep M K)) hp
  have hn : 0 < √n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hf.pos)
  have ht := one_div_pos.mpr (one_pos.trans_le hH')
  rw [← div_div_div_cancel_right₀ hn.ne' H H']
  refine filter_good (b := fun z => bitCost (grade M P F z) (outMatch M d z).p)
    ht.le (by positivity) (fun _ => Record.weight_nonneg ..)
    (Record.sum_weight _ _ _ _ hp ha hf.mass) ?_ ?_ ?_
  · intro z
    exact (merit_le _ (gr.range hf.range z) hf.pos).trans
      (mul_le_of_le_one_left (by norm_num) (density_le_one _))
  · exact (Record.bit_cost (rep M K) (Both.ordered (rep M K)) hp ha hf.mass
      hf.range.l2 M.p).trans (pow_le_pow_left₀ (Score.nd2_nonneg ..) hf.bit _)
  · intro z hw hm hb
    refine ⟨hH', hf.pos, ?_, ?_, gr.finiteStep hf.finite z, gr.range hf.range z,
      hb, Record.eventLoss (rep M K) (Both.ordered (rep M K)) hp hf.loss z, hm⟩
    · exact lt_of_not_ge fun e => hw.not_ge (div_nonpos_of_nonpos_of_nonneg e ((len C).nonneg _))
    · apply Finset.nonempty_iff_ne_empty.mpr
      intro eq
      rw [merit_empty _ _ eq] at hm
      exact ht.not_ge hm

lemma close (hp : ∀ i j, (P i j).Valid)
    (hf : Strong M F n H)
    (h : Record.Drift (rep M K) P (Both.ordered (rep M K)) F ε) : Close M P F ε := by
  classical
  let := Fintype.ofFinite S
  simp only [Close,conditioned,finsum_eq_sum_of_fintype]
  exact h.mean hp hf.range.l2 (linearOrderOfSTO WellOrderingRel)

omit [Tensor C] [TensorMeasured C] in
lemma repeat_bound (hf : Strong M F n H) :
    2 * (1 / √(Fintype.card I)) * √(Fintype.card (I × K)) ≤ 2 * √(Fintype.card K) ∧
    bitCost F (rep M K) ≤ (Fintype.card K : ℝ) * (H / √n) := by
  constructor
  · obtain ⟨i,_⟩ := hf.active
    let : Nonempty I := ⟨i⟩
    rw [Fintype.card_prod, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
    apply le_of_eq
    field_simp
  · rw [← Nat.card_eq_fintype_card]
    exact
      (bitCost_repeat F hf.range.l2 M.p K).trans
        (mul_le_mul_of_nonneg_left hf.bit (Nat.cast_nonneg _))

end

lemma product (K : Type) [Fintype K] (u : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ η > 0, ∀ x : K → ℝ, (∀ k, |x k - u| ≤ η) →
      |u ^ Fintype.card K - ∏ k, x k| ≤ c := by
  have h : Continuous (fun x : K → ℝ => ∏ k, x k) := by fun_prop
  obtain ⟨η,hη,he⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x := fun _ => u)) c hc
  refine ⟨η/2,half_pos hη,fun x hx => ?_⟩
  have := he (x := x) ((dist_pi_lt_iff hη).mpr fun k => by
    rw [Real.dist_eq]
    exact (hx k).trans_lt (half_lt_self hη))
  rw [abs_sub_comm]
  simpa [Real.dist_eq] using this.le

lemma threshold (H : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ H' ≥ H, 1/H' + 2 * (H/H')^2 ≤ c := by
  have h : Tendsto (fun x => 1/x + 2 * (H/x)^2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0)).add
      (((tendsto_const_nhds (x := H)).div_atTop tendsto_id).pow 2 |>.const_mul 2))
  exact ((eventually_ge_atTop H).and (h.eventually (ge_mem_nhds hc))).exists

lemma eventual_bit (k H : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, k * (H / √n) ≤ δ := by
  apply eventually_atTop.mp
  have h := ((tendsto_const_nhds (x := H)).div_atTop
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul k
  rw [mul_zero] at h
  exact h.eventually (ge_mem_nhds hd)

/-- Closure relative to the shear and flex modules. -/
public theorem law [HasShear] [HasFlexExtension] : Law := by
  let := hasMatchMotion
  let := hasLocalRecorder
  constructor
  intro K _ _ u H hu _ hH
  let := Fintype.ofFinite K
  let v := u ^ Fintype.card K
  have hv : 0 < v := pow_pos hu _
  let c := v * (1 / H) / 8
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨η,hη,het⟩ := product K u hc
  obtain ⟨H',hH',hth⟩ := threshold H hc
  refine ⟨η,hη,H',hH',c,hc,?_⟩
  intro ε he
  have hm : 0 < min ε c := lt_min he hc
  obtain ⟨δ,hδ,hd⟩ := Record.driftBinary (L := 2 * √(Fintype.card K)) (by positivity) hm
  refine ⟨δ,hδ,?_⟩
  intro N
  obtain ⟨t,ht,h⟩ := hd N
  obtain ⟨n₀,hb⟩ := eventual_bit (Fintype.card K) H ht
  refine ⟨n₀,?_⟩
  intro I S _ _ _ C _ _ _ _ _ _ M X F n hn hs hf A P ha hp htest
  obtain ⟨hL,hbit⟩ := repeat_bound (K := K) hf
  have hd : Record.Drift (rep M K) P (Both.ordered (rep M K)) F (min ε c) :=
    h (p := rep M K) hs hf.range.l2 hf.mass (by positivity) (hf.loss.repeatK K) hL
      (hbit.trans (hb n hn)) ha hp htest
  constructor
  · exact (show _ ≤ _ from close hp hf hd).trans
      (pow_le_pow_left₀ hm.le (min_le_left ..) _)
  intro d hu'
  have h1 := (mul_le_mul_of_nonneg_left hf.test hv.le).trans
    (keep d ha hp hf.range hf.mass hf.pos hd hm.le hv.le hc.le
      (fun s i hi => het _ (hu' s i hi)))
  have h2 := upper ha hp hf d (hH.trans hH')
  linarith only [h1, h2, hth, hc, min_le_right ε c, show c = v * (1/H) / 8 from rfl]

end OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord
