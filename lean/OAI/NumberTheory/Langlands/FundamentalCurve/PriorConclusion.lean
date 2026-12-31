module
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.PriorKit.PriorScale
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TightDepth
public import OAI.NumberTheory.Langlands.FundamentalCurve.RectangleTheory.RectAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TapeAct
import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.RelayRect
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh
import OAI.NumberTheory.Langlands.Profile.Cell.CellOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic
import OAI.NumberTheory.Langlands.FiberBand

/-!
# Building a kit for the prior

Inside the kit:
* the first projection is to the denominator for the full pilot
  (one time band of slightly increased height);
* the second projection is along the denominator for the tiny
  probe, a scalar box;
* both complements are given by travel q-radices;
* the input map is a p-radix;
* descent: the two denominators satisfy a second rectangle with
  our prior request between;
* error: the pilot residue realizes the image of that p-radix,
  while through the probe we have sharp control of that radix.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open ArithmeticIntersections Slot Arith

namespace Tower.Level.IsTape
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal
open _root_.Filter
open scoped Ac _root_.Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {X Y : B.R.N} {w u : NNReal}

open _root_.MeasureTheory
variable {χ : L.CompactPt} {q p : Nat.Primes}
    [B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveTight]

include hl in
private lemma margin (hχ : χ.label = some p)
    {C : Profile.Cell L.K} {i j b δ : ℝ}
    (hspan : j - i < logPrime p) (hC : ∀ z ∈ C, z.1.toAdd ∈ Set.Icc i j)
    (hb : 0 < b) (hd : 0 < δ) :
    ∃ (D : Profile L.K) (B : Box r),
      D.fiber χ =ᵐ[L.compactLaw χ.label] (fun _ => D.mass) ∧
      (∀ a, D.right (1,a) = D) ∧
      SecondRect (C.layer b) B.profile D ∧
      B.upperDepth p D.mass ≤ logPrime p * b + δ := by
  let c (η : ℝ) := (logPrime p * (b + η) + η * logPrime p) * Real.exp η
  have hc : ∀ᶠ η in 𝓝[>] (0 : ℝ), c η < logPrime p * b + δ :=
    ((show Continuous c from by unfold c; fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa [c])))
  have hη : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < min (i + logPrime p - j) r :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (lt_min (by linarith only [hspan]) hl.tape.pos))
  obtain ⟨η, ec, eη, ηpos⟩ := (hc.and (hη.and self_mem_nhdsWithin)).exists
  change 0 < η at ηpos
  obtain ⟨hi,hr⟩ := lt_min_iff.mp eη
  let probe : Box r := ⟨⟨0,η,ηpos,by simpa using hr.le⟩, η, ηpos⟩
  obtain ⟨D,hD⟩ := Profile.exists_onBand (G := L.K) χ i (logPrime p) (h := fun _ => b + η)
    measurable_const (fun _ => add_nonneg hb.le ηpos.le) (fun _ => le_rfl)
  have hp := χ.hasPeriod_stab
  have ep : (Place.ratEquiv.symm χ.label).period = logPrime p := by
    rw [hχ, Place.ratEquiv_symm_some, Place.finite_period, FinPlace.q_rat,
      show (FinPlace.ratEquiv.symm p).p = p from FinPlace.ratEquiv.apply_symm_apply p]
    rfl
  rw [ep] at hp
  have hae : D.fiber χ =ᵐ[L.compactLaw χ.label] (fun _ => logPrime p * (b + η)) := by
    rw [Profile.fiber_onBand (l := logPrime p) hp i ⟨1, by simp [hp.span_pos (logPrime_pos _) ]⟩ (fun _ => b + η) hD]
    exact χ.ae_compactLaw_orbit.mono fun _ hy => Set.indicator_of_mem hy _
  have m : D.mass = logPrime p * (b + η) := by
    rw [← χ.integral_fiber, integral_congr_ae hae]
    simp
  refine ⟨D, probe, by rwa [m], ?_, ?_, by rw [m]; exact ec.le⟩
  · intro a
    ext z
    rw [Profile.right_apply, hD, hD z]
    simp
  · intro z x hx hz
    obtain ⟨xl,xu⟩ := hC x (C.support_layer _ hx.ne')
    have zh := (probe.bar_pos_iff MeasurableSet.univ).mp hz
    obtain ⟨zl,zu⟩ : z.1.toAdd ∈ Set.Ioc 0 η := zh.1
    have zw : (z*x).1.toAdd ∈ Set.Ico i (i+logPrime p) := by
      change z.1.toAdd + x.1.toAdd ∈ _
      constructor
      · linarith only [xl,zl]
      · linarith only [xu,zu,hi]
    have e : probe.profile z = η := probe.bar_mem _ zh
    have le : 1 ≤ z.scale := Real.one_le_exp zl.le
    rw [hD, Set.indicator_of_mem zw, e, add_comm b]
    exact add_le_add le_rfl ((div_le_self hx.le le).trans (C.layer_apply_le hb.le _))

variable [WindowCore] [RectangleTheory]

omit [HaveTight] in
private theorem rectangle {X A D : Profile L.K}
    (hr : SecondRect X A D) (f) (w u : NNReal) (hw : (f+X).mass ≤ w) :
    L.unary.ten.rect (hl.kernel u D) (hl.kernel w f) ≤
      hl.jet w (f+X) (hl.kernel u A) := by
  rw [← L.D.sub.incl.app_le_app, hl.onWires.incl_jet hw, hl.onWires.incl_kernel,
    TensorPP.rect, L.D.sub.incl.app_inf, L.D.sub.incl.app_cyl, B.R.wires_cyl,
    hl.onWires.incl_kernel, show L.D.sub.incl (L.unary.ten.lcyl (hl.wire u) (hl.kernel w f)) =
      _ from hl.inclDen ..]
  exact RectangleTheory.second hl.jetSetup hl.jetSetup (p := .tape) hw u.property hr

omit [RectangleTheory] [HaveTight] in
private theorem Skid.splits {hl : L.IsTape l} {P : RankPP B.R.N}
    {σ : Obs L.unary.toRankPP P} {q} (s : hl.Skid q σ)
    {f : Profile L.K} (hf : f.mass ≤ u) :
    Split P.toRawPP (hl.rad q f.tightWidth u) (σ.sp (hl.kernel u f)) :=
  ⟨s.pre_tight hf, s.covers hf⟩

omit [RectangleTheory] [WindowCore] in
private theorem captures (hp : p ∈ t.uses) (hχ : χ.label = some p)
    {D : Profile L.K} (e : D.fiber χ =ᵐ[L.compactLaw χ.label] (fun _ => D.mass))
    (w : NNReal) :
    L.unary.map (hl.rad p w (w + D.tightWidth)) ⊤ ≤
      χ.residue (hl.kernel _ D) := by
  let u := w + D.tightWidth
  have hf : D.mass ≤ u := (show D.tightWidth ≤ u from le_add_self)
  have le : w ≤ u := le_self_add
  have A := hl.arcLaws χ.label
  rw [A.kernel hf rfl, ← A.prime_kernel hp hχ.symm le,
    show (u:ℝ) - w = D.mass from add_sub_cancel_left _ _]
  have hc : Arc.EndDate (L.compactLaw χ.label) u (fun _ => D.mass) :=
    ⟨fun _ => D.mass_nonneg, measurable_const, integrable_const _, by simpa using hf⟩
  exact ((A.shows (χ.endDate hf)).toReady.kernel_congr_ae (A.shows hc).toReady e).ge

variable [HaveCanSpec] [HaveMixed] [ChamberGrade] [HaveTapeDepth]

private theorem buildPrior : hl.Prior := by
  intro q hq p hp hne χ hχ C whole i j span band b ε hb hε
  let δ := ε / t.mult
  have hd : 0 < δ := div_pos hε hl.tape.mult_pos
  obtain ⟨D,Bx,ed,inv,rect,cheap⟩ := margin hl hχ span band hb hd
  let F : Profile L.K := Bx.profile
  let w := F.tightWidth
  let u := w + D.tightWidth
  let z := hl.rad q D.tightWidth u
  have hd' : D.mass ≤ u := (show D.tightWidth ≤ u from le_add_self)
  have le : w ≤ u := le_self_add
  have hf : F.mass ≤ u := le
  have fixed : L.constants.mem (L.unary.map z ⊤) := by
    rw [L.mem_constants]
    intro a
    rw [(L.D.action.act _).app_map, (L.D.action.act _).app_top]
  let k : PriorKit hl :=
    { E := hl.wire w
      Z := hl.wire u
      α := hl.rad p w u
      β := hl.rad q w u
      P := hl.kernel u D
      Q := L.unary.map z ⊤
      K := hl.kernel u F
      compl := ((hl.skid_id hq).splits hd').compl
      split := (hl.skid_id hq).splits hf
      inv := fun a => ⟨by rw [hl.kernel_action, inv], (L.mem_constants.mp fixed) _⟩ }
  apply k.prior_of_positive hq hp hne hχ whole hb.le hd.le
    (by simp [δ, mul_div_cancel₀, hl.tape.mult_pos.ne'])
  · change 0 < L.unary.mass (hl.tight F)
    rw [hl.tightLaws.mass]
    simpa [F, Bx.mass_profile] using mul_pos hl.tape.mult_pos Bx.mass_pos
  · have hv : some q ≠ χ.label := by simpa [hχ]
    constructor
    · change IsCompl (χ.residue (hl.kernel u D)) (χ.residue (L.unary.map z ⊤))
      rw [(L.compactCalendar.tangent χ).fixed fixed]
      exact ((hl.skid_residue hq χ hv).splits hd').compl
    · exact hl.captures hp hχ ed _
    · exact fun e d => (hl.skid_eval hq hv e d).splits hf
    · rw [hχ]
      intro e d
      have h := hl.compact_upper hp e d (show F ≤ _ from le_rfl) le le_rfl
      rw [show (u:ℝ) - w = D.mass from add_sub_cancel_left _ _] at h
      exact (((L.evalRead_tangent _ e).good d).anti cheap _).trans h
  · intro a ha
    constructor
    · exact Profile.Cell.layer_mono le_rfl (le_add_of_nonneg_right hb.le)
    · intro _ hw
      rw [k.rect_iff, C.layer_add ha hb.le]
      rw [C.layer_add ha hb.le] at hw
      exact hl.rectangle rect _ _ _ hw

end Tower.Level.IsTape

public theorem HavePrior.make [HaveTight] [WindowCore] [RectangleTheory]
    [HaveCanSpec] [HaveMixed] [ChamberGrade] [HaveTapeDepth] :
    HavePrior where
  prior hl := hl.buildPrior

end OAI.NumberTheory.Langlands.FundamentalCurve
