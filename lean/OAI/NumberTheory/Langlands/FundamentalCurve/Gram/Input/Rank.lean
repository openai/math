module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.Cloud
import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.Prune
import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.Signs
import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.Expansion
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Positive probability of full rank

As in the measured lemma's signed-moment argument, simplified by
exact consistency. Take arbitrarily long lists by doubling. The RHS after
sign averaging is recursive by independence; the LHS would strictly beat
the leading term if rank d were impossible.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gram

open Filter Set MeasureTheory

namespace Input
open scoped BigOperators

variable {A Z : Type} [One Z]
  {q : Z → A} {D : Data A} {d : ℕ} {a β : ℝ} {g T : Labels D}

private def vals (q : Z → A) (D : Data A)
    {I : Type} [Fintype I] [Nonempty I] (w : D.W I) : (I → ℤ) → ℝ :=
  D.receipt (fun _ => q 1) w

private def tr (q : Z → A) (D : Data A)
    (I : Type) [Fintype I] [Nonempty I] (w : D.W I) : ℝ :=
  ∑ i, vals q D w (unit i)

private def err (q : Z → A) (D : Data A)
    (I : Type) [Fintype I] [Nonempty I] (w : D.W I) : ℝ :=
  ∑ i, vals q D w (unit i)^2

private def payout (q : Z → A) (β : ℝ) (D : Data A) (g T : Labels D)
    (I : Type) [Fintype I] [Nonempty I] :=
  ∫ w, Expansion.pay β (g I w) (T I w) (tr q D I w) ∂(D.law I)

private def budget (q : Z → A) (β : ℝ) (D : Data A) (g T : Labels D)
    (I : Type) [Fintype I] [Nonempty I] :=
  payout q β D g T I + 2 * ∫ w, err q D I w ∂(D.law I)

variable [AddCommGroup A] [Module ℝ A]
  (h : Input q a β d D g T) (I : Type) [Fintype I] [Nonempty I]
include h

private theorem diag (i : I) :
    MemLp (fun w => vals q D w (unit i)) 2 (D.law I) ∧
      (∫ w, vals q D w (unit i) ∂(D.law I)) = a := by
  let e : Unit ↪ I := ⟨fun _ => i, fun _ _ _ => rfl⟩
  let u w := vals q D w (unit ())
  have hau := h.signed Unit (unit ()) (fun _ => .inl (by simp [unit]))
  have he : (fun w => vals q D w (unit i)) =ᵐ[D.law I] u ∘ D.pull e := by
    filter_upwards [h.toLaws.exists_cloud (Test.const q 1 I),
      h.toLaws.restrict e (Test.const q 1 I)] with w ⟨v,hv⟩ hr
    change stamp v = vals q D w at hv
    change vals q D w _ = vals q D (D.pull e w) _
    have hv' : stamp (v ∘ e) = vals q D (D.pull e w) := hr v hv
    rw [← hv, ← hv', stamp, stamp, mark_unit, mark_unit]; rfl
  refine ⟨(hau.second.comp_measurePreserving (h.mp _)).ae_eq he.symm, ?_⟩
  rw [integral_congr_ae he]
  exact (integral_pull (h.mp e) u hau.second.aestronglyMeasurable).trans (by simpa [u,vals,Data.receipt] using hau.mean)

private theorem it2 : MemLp (tr q D I) 2 (D.law I) :=
  memLp_finsetSum _ fun i _ => (h.diag I i).1

private theorem it : Integrable (tr q D I) (D.law I) := by
  let := h.prob I
  exact (h.it2 I).integrable (by norm_num)

private theorem mt : (∫ w, tr q D I w ∂(D.law I)) = a * Fintype.card I := by
  let := h.prob I
  unfold tr
  rw [integral_finsetSum]
  · simp [fun i => (h.diag I i).2, mul_comm]
  · exact fun i _ => (h.diag I i).1.integrable (by norm_num)

private theorem ie : Integrable (err q D I) (D.law I) := by
  unfold err
  simp only [pow_two]
  exact integrable_finsetSum _ fun i _ => (h.diag I i).1.integrable_mul (h.diag I i).1

private theorem ip : Integrable
    (fun w => Expansion.pay β (g I w) (T I w) (tr q D I w)) (D.law I) := by
  let := h.prob I
  exact Expansion.pay_integrable β (h.cal I) (h.it2 I)

private theorem adds : ∀ᵐ w ∂(D.law (I ⊕ I)),
    tr q D _ w = tr q D I (D.pull .inl w) + tr q D I (D.pull .inr w) ∧
    err q D _ w = err q D I (D.pull .inl w) + err q D I (D.pull .inr w) := by
  have ht := Test.const q 1 (I ⊕ I)
  filter_upwards [h.toLaws.exists_cloud ht, h.toLaws.restrict .inl ht,
    h.toLaws.restrict .inr ht] with w ⟨v,hv⟩ hl hr
  have hl' : stamp (v ∘ Sum.inl) = vals q D (D.pull .inl w) := hl v hv
  have hr' : stamp (v ∘ Sum.inr) = vals q D (D.pull .inr w) := hr v hv
  change stamp v = vals q D w at hv
  simp only [tr, err, ← hl', ← hr', ← hv, Fintype.sum_sum_type, stamp, mark_unit,
    Function.comp_apply]
  trivial

private theorem payout_double :
    payout q β D g T (I ⊕ I) = 2 * payout q β D g T I +
      (2+β)*(a * Fintype.card I)^2 := by
  let := h.prob I
  let f (w : D.W (I ⊕ I)) : D.W I × D.W I := (D.pull .inl w, D.pull .inr w)
  have hf : MeasurePreserving f (D.law _) ((D.law I).prod (D.law I)) := by
    refine ⟨(h.mp _).measurable.prodMk (h.mp _).measurable, h.pair _ _ ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,h⟩
    cases h
  let Z (w : D.W I × D.W I) :=
    Expansion.pay β (g I w.1 + g I w.2) (T I w.1 + T I w.2)
      (tr q D I w.1 + tr q D I w.2)
  have hz : Measurable Z := by
    have hg := (h.cal I).meas_g
    have hT := (h.cal I).meas_T
    have ht : Measurable (tr q D I) :=
      Finset.measurable_fun_sum _ fun i _ => (h.fees I).meas _ (Test.const _ _ _) _
    unfold Z Expansion.pay bracket form
    fun_prop
  have ha : (fun w => Expansion.pay β (g _ w) (T _ w) (tr q D _ w)) =ᵐ[D.law _] Z ∘ f := by
    filter_upwards [h.adds_g I, h.adds_T I, h.adds I] with w hg ht hs
    rw [hg, ht, hs.1]
    rfl
  have iz := (hf.integrable_comp hz.aestronglyMeasurable).mp ((h.ip _).congr ha)
  unfold payout
  rw [integral_congr_ae ha]
  exact (integral_pull hf Z iz.1).trans
    (Expansion.doubling β (h.cal I) (h.it I) (h.mt I) (h.ip I) iz)

private theorem budget_double :
    budget q β D g T (I ⊕ I) = 2 * budget q β D g T I +
      (2+β)*(a * Fintype.card I)^2 := by
  have ie' (e : I ↪ I ⊕ I) : Integrable (fun w => err q D I (D.pull e w)) (D.law _) :=
    ((h.mp e).integrable_comp (h.ie I).1).mpr (h.ie I)
  unfold budget
  rw [h.payout_double I, integral_congr_ae ((h.adds I).mono fun _ hw => hw.2),
    integral_add (ie' _) (ie' _),
    integral_pull (h.mp _) _ (h.ie I).1, integral_pull (h.mp _) _ (h.ie I).1]
  ring

omit h in
private theorem via_average {Ω B : Type} [MeasurableSpace Ω] [Fintype B] {μ : Measure Ω}
    {L R : Ω → ℝ} (il : Integrable L μ) (ir : Integrable R μ)
    (gap : B → Ω → ℝ)
    (hg : ∀ b, Integrable (gap b) μ ∧ (∫ w, gap b w ∂μ) ≤ 0)
    (hle : ∀ᵐ w ∂μ, L w - R w ≤ 𝔼 b, gap b w) :
    (∫ w, L w ∂μ) ≤ (∫ w, R w ∂μ) := by
  simp only [Fintype.expect_eq_sum_div_card] at hle
  have i := (integrable_finsetSum Finset.univ fun b _ => (hg b).1).div_const (Fintype.card B)
  rw [← sub_nonpos, ← integral_sub il ir]
  refine (integral_mono_ae (il.sub ir) i hle).trans ?_
  rw [integral_div, integral_finsetSum _ fun b _ => (hg b).1]
  exact div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun b _ => (hg b).2) (by positivity)

private def gap (q : Z → A) (β : ℝ) (D : Data A) (g T : Labels D)
    (I : Type) [Fintype I] [Nonempty I] (b : I → Bool) (w : D.W I) :=
  (vals q D w (Signs.ε b))^2 - Expansion.pay β (g I w) (T I w) (vals q D w (Signs.ε b))

private theorem gap_bound (b) :
    Integrable (gap q β D g T I b) (D.law I) ∧
      (∫ w, gap q β D g T I b w ∂(D.law I)) ≤ 0 := by
  let := h.prob I
  have hs := h.signed I _ (Signs.valid b)
  have hs2 : MemLp (fun w => vals q D w (Signs.ε b)) 2 (D.law I) := hs.second
  have i : Integrable (fun w => (vals q D w (Signs.ε b))^2) (D.law I) := by
    simp only [pow_two]
    exact hs2.integrable_mul hs2
  have j := Expansion.pay_integrable β (h.cal I) hs2
  refine ⟨i.sub j, ?_⟩
  unfold gap
  rw [integral_sub i j]
  exact sub_nonpos.mpr hs.le

variable [NeZero d]

private def lowRank (q : Z → A) (d : ℕ) [NeZero d] (D : Data A) : Prop :=
  ∀ᵐ w ∂(D.law (Fin d)), ∀ v : Fin d → V d, stamp v = vals q D w → ¬ LinearIndependent ℝ v

private theorem low (hl : lowRank q d D) (m t : ℝ) :
    (2*m + 4*t)*(a * Fintype.card I) -
      (m^2 + 2*((d : ℝ)-1)*t^2) ≤ budget q β D g T I := by
  classical
  let := h.prob I
  have il := (h.it I).const_mul (2*m+4*t)
  have ic := integrable_const (μ := D.law I) (m^2 + 2*((d : ℝ)-1)*t^2)
  have ie := (h.ie I).const_mul 2
  unfold budget payout
  rw [← h.mt I, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h.ip I) ie]
  have k := integral_sub il ic
  simp only [integral_const, probReal_univ, one_smul] at k
  rw [← k]
  refine via_average (il.sub ic) ((h.ip I).add ie) _ (h.gap_bound I) ?_
  have sp := Test.const q 1 I
  filter_upwards [h.toLaws.exists_cloud sp,
    ae_all_iff.mpr (fun e : Fin d ↪ I => h.toLaws.restrict e sp),
    ae_all_iff.mpr (fun e : Fin d ↪ I => (h.mp e).quasiMeasurePreserving.ae hl)]
    with w ⟨v,hv⟩ hr hw
  have lb := Signs.lower v (fun e => hw e _ (hr e v hv)) m t
  change stamp v = vals q D w at hv
  have tv : (𝔼 b, stamp v (Signs.ε b)) = ∑ i, stamp v (unit i) := by
    rw [Signs.expect]
    simp [stamp]
  simp only [tr, err, gap, ← hv,
    Expansion.pay, Finset.expect_sub_distrib, Fintype.expect_const]
  rw [← Finset.expect_mul, tv]
  linarith only [lb]

private theorem growing (hl : lowRank q d D) (k : ℕ) :
    (a^2 + a/2 + (k+1)/8 : ℝ) * (Fintype.card I)^2 ≤ budget q β D g T I := by
  induction k generalizing I with
  | zero =>
    have lb := h.low I hl (a * Fintype.card I) (Fintype.card I / 4)
    rw [← h.dim] at lb
    push_cast
    linarith only [lb]
  | succ k ih =>
    have lb := ih (I ⊕ I)
    rw [Fintype.card_sum, Nat.cast_add, h.budget_double I] at lb
    have e : (2+β)*(a * Fintype.card I)^2 =
        2*(a^2 + a/2)*(Fintype.card I)^2 := by
      linear_combination (a * (Fintype.card I)^2) * h.inv
    rw [e] at lb
    push_cast
    linarith only [lb, show 0 ≤ (k:ℝ) * (Fintype.card I)^2 by positivity]

/-- Some positive mass of bases at a word of length `d`. -/
theorem attained :
    ∃ᶠ w in ae (D.law (Fin d)), ∃ v : Fin d → V d,
      stamp v = D.receipt (fun _ => q 1) w ∧ LinearIndependent ℝ v := by
  intro hw
  have hl : lowRank q d D :=
    hw.mono fun _ hn v hv hli => hn ⟨v,hv,hli⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (8 * (budget q β D g T Unit - (a^2+a/2)))
  have lb := h.growing Unit hl k
  simp at lb
  linarith only [hk,lb]

end Input

end OAI.NumberTheory.Langlands.FundamentalCurve.Gram
