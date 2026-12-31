module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.CompactStage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ChamberTerminal
import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Pressure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalLemmas
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactDates
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.CompactKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.ConvDense
import OAI.NumberTheory.Langlands.Profile.Conv
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TapeArc
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic

/-! Arrival for pages of compact profiles. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal
open _root_.MeasureTheory
open ArithmeticIntersections Arith _root_.Filter
open scoped Ac _root_.Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {X Y : B.R.N} {w u : NNReal}
variable {v : Option Nat.Primes} {d : L.CompactPt → ℝ}

variable [HaveCompactRead] [HaveMixed] [WindowCore] [HaveCanSpec]
    [B.Valid] [T.Valid]


variable (x : L.CompactPt) (hx : x.label = v)
include hx

omit [HaveCanSpec] in
private theorem erode (e : (B.compact v).Eval) {s} (hs : 0 ≤ s)
    {E U f : Profile L.K} (he : Contact.Erodes f U E)
    (hf : f.mass ≤ w) (hE : E.mass ≤ w) (hu : s ≤ U.fiber x (L.compactPt v e)) :
    (L.evalRead v e s).sp ((hl.fromPt x E).K w) ≤
      (L.evalRead v e s).sp (hl.kernel w f) := by
  have hh := (L.mixedLaw hl v e x hx).erode he hf hE hs hu
  unfold mixedOverlap at hh
  erw [e.overlap_eq, hl.tanKernel_eq_residue, ← hl.onWires.incl_kernel] at hh
  change gap ⊤ ((L.evalRead v e s).sp ((hl.page f).K w) ⊔
    (L.evalRead v e s).sp ((hl.fromPt x E).K w)) = s * (hl.ledger.mult * _) at hh
  have hp := (L.evalRead_tangent v e).good s
  rw [gap, top_inf_eq, hp.rk_top, max_eq_left hs] at hh
  have g := hl.holds_page f
  change _ ≤ (L.evalRead v e s).sp ((hl.page f).K w)
  by_contra hn
  have hr := rk_strictMono (lt_of_le_not_ge le_sup_left (mt sup_le_iff.mp (fun h => hn h.2)))
  rw [hp.rk_sp, max_eq_left hs, g.rk_K hf, mul_sub, mul_sub] at hr
  rw [g.mass] at hh
  exact hr.ne' (sub_eq_iff_eq_add'.mp hh ▸ by ring)

variable [ChamberGrade]

private theorem erode_mark (e : (B.compact v).Eval) (s)
    {E U f : Profile L.K} (he : Contact.Erodes f U E)
    (hf : f.mass ≤ w) (hE : E.mass ≤ w) :
    (L.evalRead v e s).sp ((hl.fromPt x E).K w) ≤
      (L.evalRead v e s).mark (U.fiber x (L.compactPt v e)) _ ⊔
        (L.evalRead v e s).sp (hl.kernel w f) := by
  let t := U.fiber x (L.compactPt v e)
  have ht : 0 ≤ t := U.fiber_nonneg ..
  have h := erode hl x hx e (le_max_right ..) he hf hE
    (max_le (min_le_right s t) ht)
  unfold evalRead at h
  rw [WinRead.chamber_sp, WinRead.chamber_sp] at h
  obtain ⟨i⟩ := e.segment s t
  have h := i.mono h
  rw [i.atSp, i.atSp] at h
  rw [sup_comm]
  exact le_sup_left.trans h

omit [HaveCanSpec] [WindowCore] [HaveCompactRead] [ChamberGrade] in
theorem fiber_l1 (f g : Profile L.K) :
    (∫ y, |f.fiber x y - g.fiber x y| ∂(L.compactLaw v)) ≤ dist f g := by
  subst v
  rw [Profile.dist_eq_mass_sup_sub_inf, ← x.integral_fiber, ← x.integral_fiber (f ⊓ g),
    ← integral_sub (x.integrable_fiber _) (x.integrable_fiber _)]
  apply integral_mono
    ((x.integrable_fiber f).sub (x.integrable_fiber g)).abs
    ((x.integrable_fiber _).sub (x.integrable_fiber _))
  intro y
  exact abs_sub_le_iff.mpr
    ⟨sub_le_sub (Profile.fiber_mono x le_sup_left y) (Profile.fiber_mono x inf_le_right y),
      sub_le_sub (Profile.fiber_mono x le_sup_right y) (Profile.fiber_mono x inf_le_left y)⟩

omit hx [B.Valid] [T.Valid] [HaveMixed] [HaveCanSpec] [WindowCore] [HaveCompactRead]
  [ChamberGrade] in
private theorem close_trim {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
    [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
    (E : Profile G) {ε} (he : 0 < ε) : ∃ a > 0, dist (E.trim a) E ≤ ε := by
  simp only [Profile.dist_eq_mass_sup_sub_inf, sup_eq_right.mpr (E.trim_le _),
    inf_eq_left.mpr (E.trim_le _)]
  rcases le_total E.mass ε with h|h
  · exact ⟨1, zero_lt_one, (sub_le_self _ (E.trim _).mass_nonneg).trans h⟩
  have k : ENNReal.ofReal (E.mass - ε) < E.fee (TimeGroup.kappa G) := by
    rw [E.fee_kappa]
    exact (ENNReal.ofReal_lt_ofReal_iff (he.trans_le h)).mpr (by linarith)
  obtain ⟨a,ha,hi⟩ := E.exists_fee_trim k
  rw [Profile.fee_kappa] at hi
  have hlt : E.mass - ε < (E.trim a).mass :=
    lt_of_not_ge (fun h => hi.not_ge (ENNReal.ofReal_le_ofReal h))
  exact ⟨a,ha,by linarith⟩

private theorem compact_low (q : Nat.Primes) (d) {E : Profile L.K}
    (hc : Continuous E) :
    (hl.path q).Low (B.compact v).law (receive L v d)
      (fun e => E.fiber x (L.compactPt v e)) (hl.fromPt x E).K := by
  intro ε he
  obtain ⟨a,ha,close⟩ := close_trim E he
  obtain ⟨U,hU,c,ch,g⟩ := Contact.eventually_erodes_trim hc ha
  have up : Tendsto (fun u : NNReal => (u:ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [eventually_gt_atTop 0, up.eventually (eventually_ge_atTop E.mass)]
    with u hu hw
  have page := (hl.candidate_fromPt x E).clear
  rw [x.integral_fiber] at page
  refine ⟨(page hw).1, ?_⟩
  filter_upwards [l.source.eventually_focus u hU ch,
    (l.source.aims_focusing u 1).mass_lt tendsto_const_nhds hu] with f hf fit
  have er := g f ⟨fun z hz => by simpa using hf.support hz, hf.le⟩
  subst v
  have i : Integrable (fun y => |(E.trim a).fiber x y - E.fiber x y|)
      (L.compactLaw x.label) := ((x.integrable_fiber _).sub (x.integrable_fiber _)).abs
  refine ⟨fun e => (E.trim a).fiber x (L.compactPt _ e), ?_, ?_, ?_⟩
  · exact (screen _ _ d).integrable i
  · rw [L.compactLaw_eq_map] at i
    exact (integral_map (screen _ _ d).measurable.aemeasurable
      i.aestronglyMeasurable).symm.trans_le (by
        rw [← L.compactLaw_eq_map]
        exact (fiber_l1 x rfl _ _).trans close)
  · exact Eventually.of_forall fun e => erode_mark hl x rfl e _ er fit.le hw

variable {hl} {q : Nat.Primes}
    (h : (hl.path q).Lit (L.compactLaw v) (B.compact v).law (L.compactPt v) w d (receive L v d))

theorem drop_cont (hq : q ∈ t.uses) (hne : some q ≠ v)
    {E : Profile L.K} (hc : Continuous E) (hw : E.mass ≤ w) (y : L.unary.pred X) :
    h.Drop ((hl.fromPt x E).jet w y) (E.fiber x) y := by
  subst v
  have candidate := hl.candidate_fromPt x E
  exact h.drop_all candidate.holds (candidate.travels hq hne) (by rwa [x.integral_fiber])
    rfl (hl.compact_low x rfl q _ hc) (hl.thin q) y


theorem drop_profile (hq : q ∈ t.uses) (hne : some q ≠ v)
    {E : Profile L.K} (hw : E.mass ≤ w) (y : L.unary.pred X) :
    h.Drop ((hl.fromPt x E).jet w y) (E.fiber x) y := by
  subst v
  obtain ⟨k,hk,_,_,_,lim,_⟩ := Profile.exists_approx_identity (G := L.K)
  let f (n) := (k n).convolve E
  have fit n : (f n).mass ≤ w := by simpa [f, hk] using hw
  have δ := tendsto_iff_dist_tendsto_zero.mp (lim E)
  refine h.drop_limit
    (fun n => drop_cont x rfl h hq hne (Profile.continuous_convolve ..) (fit n) y)
    ?_ tendsto_const_nhds (fun _ => (x.integrable_fiber _).sub (x.integrable_fiber _))
    (squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun _ => fiber_l1 x rfl ..) δ)
  rw [tendsto_iff_dist_tendsto_zero]
  have d := (δ.const_mul t.mult).mul_const (L.unary.mass X - rk y)
  rw [mul_zero, zero_mul] at d
  exact squeeze_zero (fun _ => dist_nonneg) (fun n =>
    ((L.compactCalendar.tangent x).dist_le _ _).trans (hl.dist_jet (fit n) hw y)) d

omit hx

theorem Candidate.drop (hq : q ∈ t.uses) (hne : some q ≠ v)
    {a : hl.ledger.Page} {c} (g : hl.Candidate v c a)
    (hc : Arc.EndDate (L.compactLaw v) w c) (y : L.unary.pred X) :
    h.Drop (a.jet w y) c y := by
  obtain ⟨x,rfl,f,hf,lim⟩ := g
  refine h.drop_limit
    (fun n => drop_profile x rfl h hq hne ((lim.le n).trans hc.fits) y)
    (lim.jet hc.fits y) tendsto_const_nhds
    (fun _ => (x.integrable_fiber _).sub hc.integrable) ?_
  have d := lim.date.const_sub (∫ z, c z ∂(L.compactLaw x.label))
  rw [sub_self] at d
  apply d.congr
  intro n
  rw [← x.integral_fiber, ← integral_sub hc.integrable (x.integrable_fiber _)]
  apply integral_congr_ae
  filter_upwards [hf n] with z hz
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hz)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
