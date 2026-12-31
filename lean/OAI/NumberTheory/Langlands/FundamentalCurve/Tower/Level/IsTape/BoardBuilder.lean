module
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.Switch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TightDepth
public import OAI.NumberTheory.Langlands.FundamentalCurve.RectangleTheory.RectAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TapeAct
import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.RelayRect
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh

/-!
# Filling a board

Just as in `../../../PriorConclusion` for a single sector.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape

open ArithmeticIntersections Arith _root_.Filter _root_.MeasureTheory Slot
open scoped Ac

attribute [local implicit_reducible] NNReal.toReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {E X Y : B.R.N} {w u : NNReal}
    {q p : Nat.Primes} {χ : L.CompactPt} {δ : ℝ}
    {f g H : Profile L.K}

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveTight]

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
    {D : Profile L.K} {s : NNReal}
    (e : ∀ y, D.fiber χ y ≤ s) (w : NNReal) :
    D.mass ≤ ((w+s : NNReal) : ℝ) ∧ L.unary.map (hl.rad p w (w+s)) ⊤ ≤
      χ.residue (hl.kernel _ D) := by
  let u := w+s
  have hf : s ≤ u := le_add_self
  have le : w ≤ u := le_self_add
  have hc : Arc.EndDate (L.compactLaw χ.label) u (fun _ => (s:ℝ)) :=
    ⟨fun _ => s.coe_nonneg, measurable_const, integrable_const _, by simpa using hf⟩
  have he : Arc.Earlier (D.fiber χ) (fun _ => (s:ℝ)) :=
    ⟨fun _ => D.fiber_nonneg .., D.fiber_measurable χ,e⟩
  have m : D.mass ≤ u := by
    rw [← χ.integral_fiber]
    exact (hc.earlier he).fits
  have A := hl.arcLaws χ.label
  refine ⟨m,?_⟩
  rw [A.kernel m rfl, ← A.prime_kernel hp hχ.symm le,
    show (u:ℝ) - w = s from add_sub_cancel_left _ _]
  exact (A.shows hc).toReady.kernel_le he

variable [HaveCanSpec] [HaveMixed] [ChamberGrade] [HaveTapeDepth]

private theorem build (hq : q ∈ t.uses) (hp : p ∈ t.uses) (hne : q ≠ p)
    (hχ : χ.label = some p) (b : Roof χ r p H δ) (i : Fin b.n) :
    ∃ k : Switch hl χ (hl.tight b.probe),
      k.target = b.part i b.F ∧ k.bound = b.box.upperDepth p (b.s i) := by
  let D := b.pilot i
  let w := b.probe.tightWidth
  let u := w + b.s i
  let z := hl.rad q D.tightWidth u
  obtain ⟨hd,cap⟩ := hl.captures hp hχ (b.bound i) w
  have le : w ≤ u := le_self_add
  have hf : b.probe.mass ≤ u := le
  have fixed : L.constants.mem (L.unary.map z ⊤) := by
    rw [L.mem_constants]
    intro a
    rw [(L.D.action.act _).app_map, (L.D.action.act _).app_top]
  have hv : some q ≠ χ.label := by simpa [hχ]
  refine ⟨{
    Z := hl.wire u
    α := hl.rad p w u
    β := hl.rad q w u
    P := hl.kernel u D
    Q := L.unary.map z ⊤
    K := hl.kernel u b.probe
    compl := ((hl.skid_id hq).splits hd).compl
    split := (hl.skid_id hq).splits hf
    compl' := ?_
    capture := cap
    split' := fun e d => (hl.skid_eval hq hv e d).splits hf
    target := b.part i b.F
    rect := ?_
    bound := b.box.upperDepth p (b.s i)
    upper := ?_
  }, rfl, rfl⟩
  · rw [(L.compactCalendar.tangent χ).fixed fixed]
    exact ((hl.skid_residue hq χ hv).splits hd).compl
  · intro v f h
    rw [add_comm _ f] at h ⊢
    rw [backside, ← L.unary.ten.braid_rect (hl.kernel u D), L.unary.map_hom_le_iff]
    exact hl.rectangle (b.rect i) _ _ _ h
  · rw [hχ]
    intro e d
    have h := hl.compact_upper hp e d b.under le le_rfl
    rwa [show (u:ℝ) - w = b.s i from add_sub_cancel_left _ _] at h

public theorem build_board (hq : q ∈ t.uses) (hp : p ∈ t.uses) (hne : q ≠ p)
    (hχ : χ.label = some p) (H) (hd : 0 < δ) :
    Nonempty (Switchboard hl χ H δ) := by
  obtain ⟨b⟩ := Roof.create χ hl.tape.pos p H hd
  choose k t e using hl.build hq hp hne hχ b
  refine ⟨⟨b.toFan,b.Q,b.F,_,?_,b.Q_mass,b.le,b.close,k,t,?_⟩⟩
  · rw [hl.tightLaws.mass]
    exact mul_pos hl.tape.mult_pos b.mass_pos
  · intro x
    rw [e]
    exact b.cost x

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
