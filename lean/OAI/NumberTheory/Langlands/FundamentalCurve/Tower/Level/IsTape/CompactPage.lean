module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.Page.Limit.PageLimit
public import OAI.NumberTheory.Langlands.FundamentalCurve.PageRead
public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactRead
public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactDates
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.UnaryRead
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TapeArc
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.Obs.Metric
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh

/-!
# Compact arcs: candidates

For now a noncanonical family: choose **any** origin x and lift
the desired date (or truncations of it) by profiles. Then take
the tangent at x of the corresponding generic jets.

This file: existence and per-page laws. Next: uniqueness (at fitting
widths), compatibility and walk, all via one beam comparison.
-/

@[expose] public noncomputable section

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

def fromPt (x : L.CompactPt) (f : Profile L.K) : hl.ledger.Page :=
  (hl.page f).post x.residue

def Candidate (v : Option Nat.Primes) (d : L.CompactPt → ℝ) (a : hl.ledger.Page) : Prop :=
  ∃ (x : L.CompactPt), x.label = v ∧ ∃ f : ℕ → Profile L.K,
    (∀ n, (f n).fiber x ≤ᵐ[L.compactLaw v] d) ∧
    Ledger.Page.Limit (fun n => (f n).mass) (fun n => hl.fromPt x (f n))
      (∫ y, d y ∂(L.compactLaw v)) a

variable [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
variable [HaveCompactRead] [HaveCanSpec]

omit [WindowCore] [HaveCanSpec] in
theorem candidate_fromPt (x : L.CompactPt) (f : Profile L.K) :
    hl.Candidate x.label (f.fiber x) (hl.fromPt x f) := by
  refine ⟨x, rfl, fun _ => f, fun _ => Eventually.of_forall (fun _ => le_rfl), ?_⟩
  rw [x.integral_fiber]
  exact ⟨fun _ => le_rfl, tendsto_const_nhds, fun _ => tendsto_const_nhds,
    fun _ _ _ => tendsto_const_nhds⟩

theorem renders_eval (e : (B.compact v).Eval) (s : ℝ) (f : Profile L.K) :
    (hl.page f).Renders f.mass (L.evalRead v e s).sp :=
  hl.renders (B.compact v).canSpec e s f

theorem travels_eval (e : (B.compact v).Eval) (s : ℝ) (f : Profile L.K)
    {q} (hq : q ∈ t.uses) (hv : some q ≠ v) :
    (hl.page f).Travels f.mass (L.evalRead v e s).sp q := by
  apply hl.travels _ _ _ _ hq
  rw [show B.P.place q = B.compact (some q) from rfl]
  exact HaveCompact.coprime B hv.symm

variable {hl} {a : hl.ledger.Page}

theorem Candidate.holds (h : hl.Candidate v d a) :
    a.Holds (∫ y, d y ∂(L.compactLaw v)) := by
  obtain ⟨x, rfl, f, _, lim⟩ := h
  exact lim.holds fun n => (hl.holds_page _).post (L.compactCalendar.tangent x)
    (fun s => hl.renders_eval x.eval s _)

theorem Candidate.travels (h : hl.Candidate v d a)
    {q} (hq : q ∈ t.uses) (hv : some q ≠ v) :
    a.Travels (∫ y, d y ∂(L.compactLaw v)) id q := by
  obtain ⟨x, rfl, f, _, lim⟩ := h
  exact lim.travels fun n => Ledger.Page.travels_post (L.compactCalendar.tangent x)
    (fun s => hl.travels_eval x.eval s _ hq hv)

omit [WindowCore] [HaveCanSpec] in
theorem Candidate.clear (h : hl.Candidate v d a) :
    a.Clear (∫ y, d y ∂(L.compactLaw v)) := by
  obtain ⟨x, rfl, f, _, lim⟩ := h
  have t := L.compactCalendar.tangent x
  refine lim.clear (fun _ => Ledger.Page.clear_post t) fun X => ?_
  have c : Continuous (x.residue (X := X)) :=
    t.obs.continuous
  suffices hp : {b : L.unary.pred X | hl.ledger.H.mem b} = {b | x.residue b = b} from hp ▸ isClosed_eq c continuous_id
  ext b
  exact ⟨fun hb => t.fixed hb, fun e => show L.constants.mem b by
    change x.residue b = b at e; rw [← e]; exact t.mem _⟩

omit [WindowCore] [HaveCanSpec] in
private theorem lift_approx (x : L.CompactPt)
    (hd : Arc.EndDate (L.compactLaw x.label) w d) :
    ∃ f : ℕ → Profile L.K, Monotone f ∧
      (∀ n, (f n).fiber x ≤ᵐ[L.compactLaw x.label] d) ∧
      Tendsto (fun n => (f n).mass) atTop (𝓝 (∫ y, d y ∂(L.compactLaw x.label))) := by
  let z (n : ℕ) y := min (d y) (n:ℝ)
  have hz n : Arc.Earlier (z n) d :=
    ⟨fun y => le_min (hd.nonneg y) (Nat.cast_nonneg _),
     hd.measurable.min measurable_const, fun _ => min_le_left ..⟩
  let μ := L.compactLaw x.label
  have step (n : ℕ) : ∃ g : Profile L.K, g.fiber x =ᵐ[μ] z (n+1) - z n := by
    have h : Arc.Earlier (z (n+1) - z n) d :=
      ⟨fun y => sub_nonneg.mpr (min_le_min le_rfl (by simp)),
       (hz _).measurable.sub (hz _).measurable,
       fun y => sub_le_iff_le_add.mpr
         ((hz _).le y |>.trans (le_add_of_nonneg_right ((hz _).nonneg y)))⟩
    obtain ⟨g,_,hg⟩ := x.exists_fiber (hd.earlier h) (fun y =>
      (sub_le_self _ ((hz n).nonneg y)).trans (min_le_right ..))
    exact ⟨g,hg⟩
  choose g hg using step
  let f := @Nat.rec (fun _ => Profile L.K) 0 (fun n p => p + g n)
  have e n : (f n).fiber x =ᵐ[μ] z n := by
    induction n with
    | zero =>
      exact Eventually.of_forall fun y => by
        have zero : Profile.fiber (0 : Profile L.K) x = 0 :=
          add_left_cancel (a := Profile.fiber (0 : Profile L.K) x) (by rw [← Profile.fiber_add]; simp)
        simp [f,z,zero,min_eq_right (show 0 ≤ d y from hd.nonneg y)]
    | succ n ih =>
      change (f n + g n).fiber x =ᵐ[μ] _
      rw [Profile.fiber_add]
      simpa only [add_sub_cancel] using ih.add (hg n)
  refine ⟨f, monotone_nat_of_le_succ (fun n y =>
    le_add_of_nonneg_right ((g n).nonneg y)),
    fun n => (e n).le.trans (Eventually.of_forall (hz n).le), ?_⟩
  have em n : (f n).mass = ∫ y, z n y ∂μ :=
    (x.integral_fiber _).symm.trans (integral_congr_ae (e n))
  simp_rw [em]
  refine tendsto_integral_of_dominated_convergence d
    (fun n => (hz n).measurable.aestronglyMeasurable) hd.integrable
    (fun n => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
  · rw [Real.norm_of_nonneg ((hz n).nonneg y)]
    exact (hz n).le y
  · apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (d y))]
      with n hn using (min_eq_left hn).symm

variable (hl) [TowerCompletionAPI] [LevelCoverAPI]

omit [HaveCanSpec] in
theorem exists_candidate (hd : Arc.EndDate (L.compactLaw v) w d) :
    ∃ a : hl.ledger.Page, hl.Candidate v d a := by
  obtain ⟨x,rfl⟩ := CompactPt.label_surjective (L := L) v
  obtain ⟨f, mono, hfd, lim⟩ := lift_approx x hd
  let s := ∫ y, d y ∂(L.compactLaw x.label)
  have le n : (f n).mass ≤ s :=
    ge_of_tendsto lim ((eventually_ge_atTop n).mono fun m h =>
      Profile.mass_le_mass (mono h))
  let k n := hl.fromPt x (f n)
  let a : hl.ledger.Page := {
    K u := limUnder atTop (fun n => (k n).K u)
    jet u _ b := limUnder atTop (fun n => (k n).jet u b)
  }
  let : L.unary.Complete := L.complete
  have converges {X} (z : ℕ → L.unary.pred X) (c : ℝ) (hc : 0 ≤ c)
      (h : ∀ n m, dist (z n) (z m) ≤ t.mult * dist (f n) (f m) * c) :
      Tendsto z atTop (𝓝 (limUnder atTop z)) := by
    have cz : CauchySeq z := by
      apply cauchySeq_of_le_tendsto_0' (fun n => t.mult * (s-(f n).mass) * c)
      · intro n m hnm
        refine (h n m).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ?_ hl.tape.mult_pos.le) hc)
        rw [Profile.dist_of_le (mono hnm)]
        exact sub_le_sub (le m) le_rfl
      · change Tendsto _ _ (𝓝 s) at lim
        simpa using (((tendsto_const_nhds (x := s)).sub lim).const_mul t.mult).mul_const c
    obtain ⟨_,e⟩ := cauchySeq_tendsto_of_complete cz
    rw [e.limUnder_eq]
    exact e
  have tangent := L.compactCalendar.tangent x
  refine ⟨a, x, rfl, f, hfd, le, lim, ?_, ?_⟩
  · intro u hu
    refine converges _ 1 zero_le_one fun n m => ?_
    rw [mul_one]
    exact (tangent.dist_le _ _).trans
      (hl.dist_kernel ((le n).trans hu) ((le m).trans hu))
  · intro u hu X b
    refine converges _ (L.unary.mass X - rk b) (sub_nonneg.mpr (rk_mono le_top)) ?_
    exact fun n m => (tangent.dist_le _ _).trans
      (hl.dist_jet ((le n).trans hu) ((le m).trans hu) b)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
