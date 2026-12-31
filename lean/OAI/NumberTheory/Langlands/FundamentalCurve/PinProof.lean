module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PinReverse
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMixed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalLemmas
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.CompactKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactDates
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorThrough
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactWarp
import OAI.NumberTheory.Langlands.Profile.Translate

/-! Pin pressure from the mixed overlap law. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections _root_.MeasureTheory

namespace Tower.Level.IsTape

variable [HaveCompactArc] [HaveMixed]
  {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
  {L : T.Level} {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
  {v : Option Nat.Primes} {w : NNReal} {d : L.CompactPt → ℝ} {b : ℝ}

private theorem pin_clear (hd : Arc.EndDate (L.compactLaw v) w d) (hb : ∀ y, d y ≤ b) :
    (t.T w).Clear (hl.pin v w d) := by
  obtain ⟨x, hx⟩ : ∃ x : L.CompactPt, x.label = v := ⟨_, label_compactPt v (Classical.ofNonempty)⟩
  subst v
  obtain ⟨f, hf, he⟩ := x.exists_fiber hd hb
  have h := hl.contactLaws.clear_tanKernel x.pt w.property f
  have hj := hl.arcLaws x.label
  erw [hl.tanKernel_eq_arc x hf, (hj.shows (x.endDate hf)).kernel_congr_ae
    (hj.shows hd).toReady he] at h
  exact h

omit [HaveCompactArc] [HaveMixed] in
private theorem overlap_imp {C : Ac.{0}} [Tensor C] {S : WireSys C} {p : WinRead S}
    {s : ℝ} (hp : p.Good s) (hs : 0 ≤ s) {X} {u v : S.pred X}
    (h : gap ⊤ (p.sp u ⊔ p.sp v) = s * (S.mass X - rk u)) :
    p.sp v ≤ p.sp u := by
  by_contra hn
  have hr := rk_strictMono (lt_of_le_not_ge le_sup_left (mt sup_le_iff.mp (fun h => hn h.2)))
  rw [hp.rk_sp, max_eq_left hs] at hr
  rw [gap, top_inf_eq, hp.rk_top, max_eq_left hs, mul_sub] at h
  exact hr.ne' (sub_right_inj.mp h)

private theorem kernel_codim {f : Profile L.K} (hf : f.mass ≤ w) :
    L.unary.mass (hl.wire w) - rk (hl.kernel w f) = t.mult * f.mass := by
  have h := hl.rankedPackets.codim w w.property f
  rw [min_eq_right hf] at h
  have hm : (t.T w).rank = L.unary.mass (hl.wire w) :=
    WinRead.rank_map_wire (F := B.R.nInclT) L.D.sub.incl (hl.wire w)
  rw [← hm, ← L.D.sub.incl.rk_app, hl.onWires.incl_kernel]
  exact h

private theorem pin_eval (x : L.CompactPt) (e : (B.compact v).Eval)
    (he : L.compactPt v e = x) (hx : x.label = v)
    (hd : Arc.EndDate (L.compactLaw v) w d)
    {f : Profile L.K} (hf : f.mass ≤ w)
    {s} (hs : 0 ≤ s) (h : Pressure x d f s) :
    (L.evalRead v e s).sp ((hl.arc v).kernel w d) ≤
      (L.evalRead v e s).sp (hl.kernel w f) := by
  subst v
  obtain ⟨U,E,heR,hs',hE⟩ := h
  have hw : E.mass ≤ w := by
    rw [← x.integral_fiber]
    exact (integral_mono_ae (x.integrable_fiber _) hd.integrable hE).trans hd.fits
  have hp := (L.evalRead_tangent _ e).good s
  have hj := hl.arcLaws x.label
  refine (hp.obs.mono ((hj.shows hd).kernel_le_ae (hj.shows (x.endDate hw)).toReady hE)).trans ?_
  apply overlap_imp hp hs
  rw [hl.kernel_codim hf]
  have hm := L.mixedLaw hl _ e x rfl
  rw [he] at hm
  have hh := hm.erode heR hf hw hs hs'
  unfold mixedOverlap at hh
  erw [e.overlap_eq, hl.tanKernel_eq_arc x hw, ← hl.onWires.incl_kernel] at hh
  exact hh

set_option backward.isDefEq.respectTransparency.types false in
private theorem pin_proof [B.R.Grouping] [B.R.GroupingEval]
    (hd : Arc.EndDate (L.compactLaw v) w d) (hb : ∀ y, d y ≤ b) :
    hl.PinLaws v w d where
  clear := pin_clear hl hd hb
  eval e _ hf _ hs h := pin_eval hl _ e rfl (label_compactPt ..) hd hf hs h
  sector hp f hf hr s hs h := by
    have hc : (t.T w).Rational (hl.pin v w d) := by
      apply Arith.Bundle.d_ne_bot.mp
      rw [pin_clear hl hd hb]
      exact EReal.zero_ne_bot
    refine hp.through (t.T w) hs _ _ ?_
    intro e
    have H := pin_eval hl _ _ rfl (label_compactPt ..) hd hf hs (h e)
    have rat := HaveLevelContact.ratContact B (B.compact v)
    change (e.expand _).Q (-s) 0 (X := t.T w) ((B.compact v).spRat _ _ _ (hl.pin v w d)) ≤
      (e.expand _).Q (-s) 0 ((B.compact v).spRat _ _ _ (l.kernel w f))
    erw [← rat _ _ _ _ hc, ← rat _ _ _ _ hr, ← hl.onWires.incl_kernel]
    exact H

end Tower.Level.IsTape

public theorem HavePin.make [HaveCompactArc] [HaveMixed] (g : ∀ R : Arith, R.GroupingKit) :
    HavePin where
  pinLaws := by
    intros B _ _ T _ _ L r t l hl v w d hd b hb
    have := g B.R
    exact Tower.Level.IsTape.pin_proof hl hd hb

/-!
For reverse pressure, a high translate of the prospective pin slot `E`
erodes with fee slot the time reversal of the corresponding translate
of `U`, into `f`. Fee survives reversal by the contact inversion law.
For frequently high returns, the fee dominates the return-fiber
integral by the high-time law. Thus window erosion costs nothing
(extra kernel covers). The translated kernel specializes in the limit
exactly as its pin, giving the limiting inclusion.
-/

open _root_.MeasureTheory _root_.Filter TimeGroup

namespace Contact

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G]

private theorem back (U : Profile G) (z) :
    U.check.weight (-1) z = U z⁻¹ / scale z := by
  change Real.exp _ * U z⁻¹ = _ / Real.exp _
  rw [neg_one_mul, Real.exp_neg, inv_mul_eq_div]

private theorem erodes_back_high {E U f : Profile G} (h : ErodesBack E U f)
    (g : TimeGroup G) :
    Erodes (E.right g) ((U.right g).check.weight (-1)) f := by
  intro a z ha
  rw [back, Profile.right_apply, Profile.right_apply]
  intro hu
  have k := h (a*g⁻¹) (z⁻¹*g⁻¹) ha ((div_pos_iff_of_pos_right z.scale_pos).mp hu)
  simp only [mul_inv_rev, inv_inv, inv_mul_cancel_left, mul_assoc] at k
  simpa only [div_div, scale_mul, mul_comm (scale z)] using k

private theorem fee_back {D : Set (TimeGroup G)} {μ : Measure (TimeGroup G)}
    (h : GoodContact D μ) (U : Profile G) :
    (U.check.weight (-1)).fee μ = U.fee μ := by
  have m : Measurable (fun z => ENNReal.ofReal (U z⁻¹)) :=
    (U.measurable.comp measurable_inv).ennreal_ofReal
  have em := lintegral_map m (μ := μ) measurable_inv
  rw [h.inv, lintegral_withDensity_eq_lintegral_mul _ ?_ m] at em
  · simpa only [Profile.fee, back, inv_inv, ← ENNReal.ofReal_mul (inv_nonneg.mpr (scale_pos _).le),
      inv_mul_eq_div, Pi.mul_apply] using em
  · exact continuous_scale.measurable.inv.ennreal_ofReal

variable [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X : Type*} [TopologicalSpace X] [T2Space X]
  [MulAction (TimeGroup G) X] [ContinuousSMul (TimeGroup G) X]

private theorem frequently_back {x : X} {p} {μ : Measure (TimeGroup G)} {m O}
    (h : OverlapLaw μ m O) (hh : High (stab G x) p μ)
    {E U f : Profile G} (he : ErodesBack E U f)
    {w} (hE : E.mass ≤ w) (hf : f.mass ≤ w)
    {s} (hs : 0 ≤ s) (hu : s ≤ U.fiber x x) :
    ∃ᶠ g : stab G x in highTime _,
      O w s (E.right g) f = s * (m * (E.right g).mass) := by
  rw [U.fiber_self] at hu
  refine (hh.frequently_le_fee_right U).mono fun g hg =>
    h.erode (erodes_back_high he g) (by rwa [Profile.mass_right]) hf hs ?_
  rw [fee_back hh.good]
  exact (ENNReal.ofReal_le_ofReal hu).trans hg

end Contact

namespace Tower.Level.IsTape

open Contact

variable [HaveCompactArc] [HaveMixed] [LevelSourceAPI]
  {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
  {L : T.Level} {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
  {v : Option Nat.Primes} {w : NNReal} {d : L.CompactPt → ℝ} {b : ℝ}

private theorem act_right (E : Profile L.K) (z : L.Z) :
    L.D.action.act z (hl.kernel w E) = hl.kernel w (E.right z) := by
  apply L.D.sub.incl.injective
  rw [← L.D.eval_incl, hl.onWires.incl_kernel, hl.onWires.incl_kernel]
  exact hl.eval_kernel w.property E z

private theorem reverse_eval (x : L.CompactPt) (e : (B.compact v).Eval)
    (he : L.compactPt v e = x) (hx : x.label = v)
    (hd : Arc.EndDate (L.compactLaw v) w d)
    {f : Profile L.K} (hf : f.mass ≤ w)
    {s} (hs : 0 ≤ s) (h : Reverse x d f s w) :
    (L.evalRead v e s).sp (hl.kernel w f) ≤
      (L.evalRead v e s).sp ((hl.arc v).kernel w d) := by
  subst v
  obtain ⟨U,E,heR,hE,hs',hd'⟩ := h
  have ht := @evalRead_tangent _ inferInstance _ inferInstance L inferInstance inferInstance _ e
  rw [he] at ht
  have hp := ht.good s
  have hj := hl.arcLaws x.label
  refine le_trans ?_ (hp.obs.mono ((hj.shows (x.endDate hE)).kernel_le_ae (hj.shows hd).toReady hd'))
  rw [← hj.kernel hE rfl]
  have lim : Tendsto (fun g : stab L.K x => (g : L.Z).scale) (highTime _) atTop :=
    Real.tendsto_exp_atTop.comp tau_high
  have := RankMetric.orderClosedTopology ((L.evalRead x.label e s).pred (hl.wire w))
  refine ge_of_tendsto_of_frequently
    (WinRead.Warp.tendsto_sp lim
      (fun g => L.warp_evalRead _ e _ (by rw [he]; exact g.property))
      (ht.matches' _) (fun _ => L.mem_constants.mp (ht.mem _) _) hp) ?_
  have ho := hl.contactLaws.overlapLaw _ e
  rw [he] at ho
  refine (frequently_back ho x.high_contact heR hE hf hs hs').mono fun g hg => ?_
  rw [hl.act_right]
  apply overlap_imp hp hs
  rw [hl.kernel_codim (by rwa [Profile.mass_right])]
  unfold Arith.Place.Eval.tapeOverlap at hg
  erw [e.overlap_eq, ← hl.onWires.incl_kernel, ← hl.onWires.incl_kernel] at hg
  exact hg

set_option backward.isDefEq.respectTransparency.types false in
private theorem reverse_proof [B.R.Grouping] [B.R.GroupingEval]
    (hd : Arc.EndDate (L.compactLaw v) w d) (hb : ∀ y, d y ≤ b) :
    hl.PinReverseLaws v w d where
  eval e _ hf _ hs h := reverse_eval hl _ e rfl (label_compactPt ..) hd hf hs h
  sector hp f hf hr s hs h := by
    have hc : (t.T w).Rational (hl.pin v w d) := by
      apply Arith.Bundle.d_ne_bot.mp
      rw [pin_clear hl hd hb]
      exact EReal.zero_ne_bot
    refine hp.through (t.T w) hs _ _ ?_
    intro e
    have H := reverse_eval hl _ _ rfl (label_compactPt ..) hd hf hs (h e)
    have rat := HaveLevelContact.ratContact B (B.compact v)
    change (e.expand _).Q (-s) 0 (X := t.T w) ((B.compact v).spRat _ _ _ (l.kernel w f)) ≤
      (e.expand _).Q (-s) 0 ((B.compact v).spRat _ _ _ (hl.pin v w d))
    erw [← rat _ _ _ _ hc, ← rat _ _ _ _ hr, ← hl.onWires.incl_kernel]
    exact H

end Tower.Level.IsTape

public theorem HavePinReverse.make [HaveCompactArc] [HaveMixed] [LevelSourceAPI]
    (g : ∀ R : Arith, R.GroupingKit) : HavePinReverse where
  toHavePin := HavePin.make g
  pinReverse := by
    intros B _ _ T _ _ L r t l hl v w d hd b hb
    have := g B.R
    exact Tower.Level.IsTape.reverse_proof hl hd hb

end OAI.NumberTheory.Langlands.FundamentalCurve
