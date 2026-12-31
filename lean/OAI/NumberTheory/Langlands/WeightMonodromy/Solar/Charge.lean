module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Returns

/-!
# Closing the detector charge

Given Stamp.balance for one Office and Harvest receipts, boost the
seam payoff at the base by detector sales at the marked ports.
Apply Kick with realized exponential returns for inactive prices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Thread Bose Tensor MeasureTheory Filter

lemma Boost.dot {K I : Type} [Field K] [Fintype I] {p : Price Space K} {x y} {c}
    (h : Boost p x y c) (l : Sheet Space (I → K)) :
    p.cost (l.zipWith x dotProduct) ≤ p.cost (l.zipWith y dotProduct) + c := by
  let f (v : I → K) : (I → K) →ₗ[K] K :=
    { toFun := dotProduct v
      map_add' := dotProduct_add v
      map_smul' := fun _ _ => dotProduct_smul .. }
  simpa only [bill, Back.applyTo, Sheet.zipWith_map_left] using! h (l.map f)

variable {R V : Type} [CommRing R] {A : Row Wires}

/-- Rescaled balance. -/
private lemma clearing (O : Office R V) (i : Index) {a : ℝ} (ha : 0 < a)
    {s s' : Sheet Space R} (st : Stamp (O.mass * i.b) O.house s s' 1)
    (u : ∀ j, (O j).T.Sample i → ℝ)
    (hu : ∀ j ∈ O.marked, Integrable (u j) ((O j).T.μ i) ∧
      ∀ w, (a:EReal) * (O j).cost i w s ≤ u j w)
    (w : O.star.T.Sample i) :
    (a:EReal) * O.star.cost i w s' ≤
      ↑((∑ j ∈ O.marked, O.wt j * ∫ z, u j z ∂((O j).T.μ i)) / O.mass) := by
  have h := O.balance i s s' st (fun j w => u j w / a)
    (fun j hj => (hu j hj).1.div_const a)

  have hb j (hj : j ∈ O.marked) w : (O j).cost i w s ≤ ↑(u j w / a) := by
    have g := mul_le_mul_of_nonneg_left ((hu j hj).2 w)
      (show 0 ≤ (↑(a⁻¹):EReal) from by positivity)
    rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ ha.ne', EReal.coe_one, one_mul,
      ← EReal.coe_mul, ← div_eq_inv_mul] at g
  have h' := mul_le_mul_of_nonneg_left (h hb w) (show 0 ≤ (a:EReal) from by positivity)
  refine le_trans h' ?_
  rw [← EReal.coe_mul]
  simp_rw [integral_div, ← mul_div_assoc, ← Finset.sum_div]
  exact le_of_eq (by congr 1; field_simp)

variable {O : Office R V} {x : Ticket R A} {y : ℝ → Ticket R A}
    {v fee l U ε S t : ℝ} {i : Index} {act pay : Sheet Space (A.Raw i.n → R)}

private lemma settle [SheetAPI] (r : Receipt O y v fee l U ε S t i act pay) (ht : 0 < t)
    (test : Stamp (O.mass * i.b) (peak O.house) (x.dn i) ((x.dn i).shift (-1))
      ((Nat.card (A.Raw i.n) : ℝ)⁻¹))
    (u : ∀ j, (O j).T.Sample i → ℝ)
    (hu : ∀ j ∈ O.marked, Integrable (u j) ((O j).T.μ i) ∧
      ∀ w, (O j).sales t 0 (x.play _) i w act ≤ u j w)
    (w : O.star.T.Sample i) :
    (t:EReal) * O.star.price x (y S) (S*t) i w ≤
      ↑((∑ j ∈ O.marked, O.wt j * ∫ z, u j z ∂((O j).T.μ i)) / O.mass +
        t/i.s + (S * v / 2 + fee / O.mass + ε)) := by
  have pos : 0 < (Nat.card (A.Raw i.n) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have st := test.dot r.stamp
  rw [mul_inv_cancel₀ pos.ne', mul_one, Sheet.zipWith_shift_left] at st
  have ha := div_pos ht i.s_pos
  simp only [Port.sales, income_zero] at hu
  have h := clearing O i ha st u hu w
  have shift (s : Sheet Space R) : O.star.cost i w (s.shift (-1)) = O.star.cost i w s + ↑(-1:ℝ) := by
    rw [Port.cost, Sheet.map_shift, (O.star.T.law i w).toLaw.sheet.shift]; rfl

  have ann : 0 ≤ (↑(t/i.s) : EReal) := by positivity
  have hp := add_le_add_left h (↑(t/i.s) : EReal)
  rw [shift, EReal.left_distrib_of_nonneg_of_ne_top ann (by simp), add_assoc,
    ← EReal.coe_mul, ← EReal.coe_add, mul_neg_one, neg_add_cancel, EReal.coe_zero, add_zero,
    Port.cost_dot, ← EReal.coe_add] at hp
  let z := (x.play O.star).dn i (O.star.T.tag i w)
  have g := mul_le_mul_of_nonneg_left ((r.boost w).dot z) ann
  rw [EReal.left_distrib_of_nonneg_of_ne_top ann (by simp), ← EReal.coe_mul,
    show ∀ a, t/i.s*(i.s/t*a) = a from fun _ => by have := i.s_pos; field_simp] at g
  have k := income_last t 0 S (x.play O.star) ((y S).play O.star) i w
  rw [sub_zero, income, earn, zero_mul, mul_zero, Rev.zero] at k
  rw [Port.price, ← k, EReal.coe_add]
  exact g.trans (add_le_add_left hp _)

open scoped Topology

private lemma jump (hl : 0 < l) (he : 0 < ε) (v a top cost : ℝ) :
    ∃ U, l < U ∧
      l/U * (((U+1)*v/2 + cost + 2*ε) - a + top) ≤ l*v/2 + ε := by
  let c := l*(v/2 + cost + 2*ε - a + top)
  obtain ⟨U,hU,h⟩ := ((eventually_gt_atTop l).and
    ((tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun x => c / x) atTop (𝓝 0)).eventually (gt_mem_nhds he))).exists
  change c / U < ε at h
  refine ⟨U,hU,?_⟩
  apply le_trans _ (add_le_add le_rfl h.le)
  apply le_of_eq
  have := hl.trans hU
  unfold c
  field_simp
  ring

private def ceiling (x : Ticket R A) (y : ℝ → Ticket R A) (v l U t ε : ℝ)
    (P : Port R) (i : Index) (w : P.T.Sample i) :=
  (1-l/U) * P.yield x (y l) l t i w + (3*ε - l*v/2)

variable [ThreadAPI] [KickAPI] [ConnectAPI]

private lemma cap
    (hv : 0 ≤ v) (he : 0 < ε) (hl : 0 < l) (hU : l < U) (hS : U+l < S)
    (hx : Sound O x) (hy : Sound O (y l))
    (hj : l/U * (((U+1)*v/2 + O.star.energy x 0 1 + 2*ε) - (-l*v+ε) +
      (O.star.energy x (y l) l + ε)) ≤ l*v/2 + ε)
    (j : V) :
    ∀ᶠ t in atTop, ∀ᶠ i in omega.f, ∀ act pay, Receipt O y v fee l U ε S t i act pay →
      let u := ceiling x y v l U t ε (O j) i
      (Integrable u ((O j).T.μ i) ∧ ∀ w, (O j).sales t 0 (x.play _) i w act ≤ u w) ∧
      (∫ w, u w ∂((O j).T.μ i)) ≤ strike O x y v j l + 4*ε := by
  filter_upwards [eventually_gt_atTop 0,
    Office.moment hx (.zero _) O.base zero_lt_one he,
    Office.moment hx hy O.base hl he,
    Office.moment hx hy j hl he] with t ht f g h
  let a := -l*v+ε
  let c := (U+1)*v/2 + O.star.energy x 0 1 + 2*ε

  let top := O.star.energy x (y l) l + ε
  have pos := hl.trans hU
  have cost : 0 ≤ O.star.energy x 0 1 := by unfold Port.energy; positivity
  have ac : a ≤ c := by
    unfold a c
    linarith [mul_nonneg (show 0 ≤ U+1 by positivity) hv, mul_nonneg hl.le hv]
  have nt : 0 ≤ top := by unfold top Port.energy; positivity
  filter_upwards [f, g, h, KickAPI.kick (hx.good j) (hy.good j)
    hl pos hS ht ac nt he (-(t*(l*t)))] with i hf hg hh k
  intro act pay r
  dsimp only [ceiling]
  refine ⟨⟨(hh.int.const_mul _).add (integrable_const _), ?_⟩, ?_⟩
  · intro w
    let b := (O j).yield x (y l) l t i w
    have near : (O j).sales t U (x.play _) i w act ≤ c := by
      have ub := Office.star_upper zero_lt_one ht hf j w
      simp only [Port.price, one_mul, Ticket.zero_play] at ub
      refine le_trans (income_sew ht.le U _ _ _ _) ((add_le_add ub (r.origin j w)).trans ?_)
      rw [← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (by unfold c; linarith only)
    have post : Outpost i U S t ((O j).burn ((O j).T.tag i w) act) := by
      simpa only [Outpost, Port.support_burn] using r.post
    have sw := k w _ post b (Port.yield_lower hl ht w) (Office.yield_dom hl ht hg j hh w)
      (hh.upper hl ht w) (r.far j w) ((r.near j w).trans
        (EReal.coe_le_coe_iff.mpr (by unfold c; linarith only [cost,he]))) near

    refine sw.trans (EReal.coe_le_coe_iff.mpr ?_)
    change _ ≤ (1-l/U)*b + (3*ε - l*v/2)
    change l/U * (c-a+top) ≤ _ at hj
    have ea : a = -l*v+ε := rfl
    linarith only [hj,ea]
  · rw [integral_add (hh.int.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    have e : 0 ≤ (O j).energy x (y l) l := by unfold Port.energy; positivity
    have ratio := div_nonneg hl.le pos.le
    have h1 := (div_le_one pos).mpr hU.le
    change _ ≤ (O j).energy x (y l) l - l*v/2 + 4*ε
    have g := mul_le_mul_of_nonneg_left ((abs_le.mp hh.close).2) (sub_nonneg.mpr h1)
    linarith only [g, mul_nonneg ratio e, mul_nonneg ratio he.le]

theorem charge [SheetAPI] : ChargeAPI where
  charge := by
    intro R V _ A O x y v fee b hv hx hy test harvest follows
    have m := O.mass_pos
    refine le_of_forall_pos_le_add (fun δ hδ => ?_)
    obtain ⟨ε,he,hε⟩ : ∃ ε : ℝ, 0 < ε ∧ O.mass * (9*ε) ≤ δ := by
      exact ⟨δ/O.mass/9, by positivity, le_of_eq (by field_simp)⟩
    have g := (O.marked.eventually_all).mpr (fun j _ =>
      (follows j).eventually (gt_mem_nhds (lt_add_of_pos_right _ he)))
    obtain ⟨l,hl,cl⟩ := ((eventually_gt_atTop 0).and g).exists
    obtain ⟨U,hU,hj⟩ := jump hl he v (-l*v+ε)
      (O.star.energy x (y l) l + ε) (O.star.energy x 0 1)
    have har := harvest l U ε hl hU he
    obtain ⟨S,hS,cs,g⟩ := ((eventually_gt_atTop (U+l)).and
      (((follows O.base).eventually (lt_mem_nhds (sub_lt_self _ he))).and har)).exists
    have pS : 0 < S := by linarith only [hS,hU,hl]

    have g' := (O.marked.eventually_all).mpr (fun j _ =>
      cap (fee := fee) hv he hl hU hS hx (hy l hl) hj j)
    obtain ⟨t,ht,r,up,low⟩ := ((eventually_gt_atTop 0).and
      (g.and (g'.and (Office.star_lower hx (hy S pS) pS he)))).exists
    have small : ∀ᶠ i in omega.f, t / i.s < ε :=
      (tendsto_const_nhds.div_atTop Thread.tendsto_s).eventually (gt_mem_nhds he)

    have stamps := test 1 zero_lt_one (fun n => (Nat.card (A.Raw n) : ℝ)⁻¹)
      (fun _ => inv_pos.mpr (Nat.cast_pos.mpr Nat.card_pos))
    obtain ⟨i,⟨act,pay,r⟩,up,low,sm,st⟩ :=
      (r.and (((O.marked.eventually_all).mpr up).and (low.and (small.and stamps)))).exists

    obtain ⟨w⟩ : Nonempty (O.star.T.Sample i) := inferInstance
    let u j := ceiling x y v l U t ε (O j) i
    have pf := settle r ht st u (fun j hj => (up j hj _ _ r).1) w
    have h := EReal.coe_le_coe_iff.mp ((low w).trans pf)
    change b O.base - ε < O.star.energy x (y S) S - S*v/2 at cs
    have h1 :
        b O.base - (fee / O.mass + 4*ε) ≤
          (∑ j ∈ O.marked, O.wt j * ∫ z, u j z ∂((O j).T.μ i)) / O.mass := by
      linarith only [cs,h,sm]
    have h2 :
        O.mass * (b O.base - (fee / O.mass + 4*ε)) ≤
          ∑ j ∈ O.marked, O.wt j * (b j + 5*ε) := by
      rw [mul_comm]
      apply ((le_div_iff₀ m).mp h1).trans
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (O.nonneg j)
      apply (up j hj _ _ r).2.trans
      have hj' : strike O x y v j l < b j + ε := cl j hj
      linarith only [hj']

    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, O.total] at h2
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, O.total]
    have eq : O.mass * (fee / O.mass) = fee := by field_simp
    linarith only [h2,hε,eq]

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
