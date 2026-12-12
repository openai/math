module

public import OAI.Yamabe.TorusCap.Cigar.TransmissionData
public import OAI.Yamabe.TorusCap.TraceInterface
import OAI.Yamabe.TorusCap.RelativeDegreeIdentities
import OAI.Yamabe.Degree.EmbeddingInvariance
import OAI.Yamabe.TorusCap.CollarGauge.GaugeParallelIdentities
import OAI.Yamabe.Gauge.OrbitSpace
import OAI.Analysis.Fredholm.IndexAlgebra
import OAI.Yamabe.Degree.AbsoluteDegree
import OAI.Yamabe.Degree.Linearization
import OAI.Yamabe.Degree.FamilyContinuity
import OAI.Yamabe.Degree.UpperCompactness

/-! The comparison from exterior test to transmission. -/

namespace OAI

noncomputable section

open scoped Topology ContDiff unitInterval
open Filter
open Yamabe.Manifolds Yamabe.Gauge Yamabe.Monopole

namespace Yamabe.TorusCap.Cigar.TransmissionEquations

variable (t : TorusAngles)

/-! ## Transmission equations -/

public theorem _root_.OAI.Yamabe.TorusCap.Cigar.transmissionRow_zero :
    transmissionRow t 0 = Prod.map (ChamberDegree.weakRow t) (capRow t) := by
  funext q
  simp only [transmissionRow, zero_smul, sub_zero, pow_two, mul_zero, ChamberDegree.weakRow,
    capRow, Prod.map, ChamberDegree.weakLin_apply, proj_apply]

public theorem _root_.OAI.Yamabe.TorusCap.Cigar.transmissionRow_eq_zero (h : ℝ)
    (u v : TangentialTrace) :
    transmissionRow t h (u, v) = 0 ↔ Transmission t h u v := by
  simp only [transmissionRow, Prod.mk_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨⟨hn, hl, hx⟩, hp, hr, hz⟩
    exact ⟨hl, hr, hp, hn, hz, hx⟩
  · rintro ⟨hl, hr, hp, hn, hz, hx⟩
    exact ⟨⟨hn, hl, hx⟩, hp, hr, hz⟩

private theorem smooth_transmission :
    ContDiff ℝ ∞ (Function.uncurry (transmissionRow t)) := by
  have hh : ContDiff ℝ ∞ (fun q : ℝ × TangentialTrace × TangentialTrace => q.1) := contDiff_fst
  have he : ContDiff ℝ ∞ (fun q : ℝ × TangentialTrace × TangentialTrace => q.2.1 - referenceTrace t) :=
    contDiff_snd.fst.sub contDiff_const
  have hc : ContDiff ℝ ∞ (fun q : ℝ × TangentialTrace × TangentialTrace => q.2.2 - referenceTrace t) :=
    contDiff_snd.snd.sub contDiff_const
  have n := ((TangentialTrace.negativeProjection t).contDiff.comp he).sub (hh.smul ((TangentialTrace.negativeProjection t).contDiff.comp hc))
  have p := ((TangentialTrace.positiveProjection t).contDiff.comp hc).sub (hh.smul ((TangentialTrace.positiveProjection t).contDiff.comp he))
  have x := ((TangentialTrace.axialProjection t).contDiff.comp he).sub ((hh.pow 2).smul ((TangentialTrace.axialProjection t).contDiff.comp hc))
  have z := ((TangentialTrace.transverseProjection t).contDiff.comp hc).sub (hh.smul ((TangentialTrace.transverseProjection t).contDiff.comp he))
  have e := n.prodMk (((TangentialTrace.longitudinalProjection t).contDiff.comp he).prodMk x)
  have c := p.prodMk (((TangentialTrace.longitudinalProjection t).contDiff.comp hc).prodMk z)
  have h := e.prodMk c
  exact h

public theorem _root_.OAI.Yamabe.TorusCap.Cigar.valid_cap :
    (capBoundaryTarget t).Valid (capRow t) where
  contDiff := by
    have h : ContDiff ℝ ∞ (fun u : TangentialTrace => u - referenceTrace t) :=
      contDiff_id.sub contDiff_const
    exact (proj t).contDiff.comp h
  equiv := by
    intro g u
    change capRow t (traceGaugeAction.act (parallelInclusion t g) u) = _
    rw [capRow, parallelInclusion_act_sub, capRow, proj_apply, proj_apply,
      TangentialTrace.p_equiv, TangentialTrace.l_equiv, TangentialTrace.transverseProjection_equiv]
    rfl

private theorem equiv_transmission_eval (h : ℝ) (g : CentralizerGroup t.roots)
    (u v : TangentialTrace) :
    transmissionRow t h (traceGaugeAction.act (parallelInclusion t g) u, traceGaugeAction.act (parallelInclusion t g) v) =
      (transmissionCondition t).representation.lin g (transmissionRow t h (u, v)) := by
  simp only [transmissionRow, parallelInclusion_act_sub, TangentialTrace.n_equiv, TangentialTrace.l_equiv, TangentialTrace.p_equiv,
    TangentialTrace.axialProjection_equiv, TangentialTrace.transverseProjection_equiv, ← map_smul, ← map_sub]
  rfl

public theorem _root_.OAI.Yamabe.TorusCap.Cigar.valid_transmission (h : ℝ) :
    (transmissionCondition t).Valid (transmissionRow t h) where
  contDiff := by
    have hh : ContDiff ℝ ∞ (fun _ : TangentialTrace × TangentialTrace => h) := contDiff_const
    have := (smooth_transmission t).comp (hh.prodMk contDiff_id)
    exact this
  equiv := fun g q => equiv_transmission_eval t h g q.1 q.2

/-! ## Ellipticity

ChamberDegree the row on the incoming modes. By the disjointness of the
spectral summands, all the coupling terms vanish, and we just get
the identity. -/

private abbrev inflow : ChamberDegree.WeakBoundaryTarget t × IncomingTrace t →L[ℝ] TangentialTrace × TangentialTrace :=
  (ChamberDegree.weakIncl t).prodMap (incl t)

open ContinuousLinearMap in
public theorem transmission_derivative (h : ℝ) (q : TangentialTrace × TangentialTrace)
    (e c : TangentialTrace) :
    fderiv ℝ (transmissionRow t h) q (e, c) =
      ((TangentialTrace.negativeProjection t e - h • TangentialTrace.negativeProjection t c, TangentialTrace.longitudinalProjection t e, TangentialTrace.axialProjection t e - h ^ 2 • TangentialTrace.axialProjection t c),
       (TangentialTrace.positiveProjection t c - h • TangentialTrace.positiveProjection t e, TangentialTrace.longitudinalProjection t c, TangentialTrace.transverseProjection t c - h • TangentialTrace.transverseProjection t e)) := by
  let E := fst ℝ TangentialTrace TangentialTrace
  let C := snd ℝ TangentialTrace TangentialTrace
  let n := TangentialTrace.negativeProjection t ∘L E - h • (TangentialTrace.negativeProjection t ∘L C)
  let p := TangentialTrace.positiveProjection t ∘L C - h • (TangentialTrace.positiveProjection t ∘L E)
  let x := TangentialTrace.axialProjection t ∘L E - h ^ 2 • (TangentialTrace.axialProjection t ∘L C)
  let z := TangentialTrace.transverseProjection t ∘L C - h • (TangentialTrace.transverseProjection t ∘L E)
  let L := (n.prod ((TangentialTrace.longitudinalProjection t ∘L E).prod x)).prod (p.prod ((TangentialTrace.longitudinalProjection t ∘L C).prod z))
  have heq : transmissionRow t h = fun u => L (u - (referenceTrace t, referenceTrace t)) := rfl
  rw [heq]
  simp only [map_sub]
  rw [fderiv_sub_const, L.fderiv]
  rfl

private theorem inbound (h : ℝ) (q : TangentialTrace × TangentialTrace)
    (w : ChamberDegree.WeakBoundaryTarget t × IncomingTrace t) :
    fderiv ℝ (transmissionRow t h) q (inflow t w) = w := by
  rw [show inflow t w = (ChamberDegree.weakIncl t w.1, incl t w.2) from rfl, transmission_derivative]
  simp only [ChamberDegree.weakIncl_apply, incl_apply, TangentialTrace.n_mk, TangentialTrace.p_mk, TangentialTrace.l_mk, TangentialTrace.axialProjection_mk,
    TangentialTrace.transverseProjection_mk, smul_zero, sub_zero]

private theorem adm_transmission (h : ℝ) :
    ((ChamberDegree.incoming t).prod (incoming t)).Admissible (transmissionRow t h) := by
  intro q
  change (fderiv ℝ (transmissionRow t h) q ∘L inflow t).IsFredholm
  have hd : fderiv ℝ (transmissionRow t h) q ∘L inflow t = .id ℝ _ :=
    ContinuousLinearMap.ext (inbound t h q)
  rw [hd]
  exact ContinuousLinearMap.isFredholm_id

/-! ## The path of islands -/

section Continuation

open Set

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]

public structure Arc (a : AffineAction G X) (b : SmoothRepresentation G Y) (f : I → X → Y)
    (K : I → Set X) : Prop where
  fred : ∀ h, ∃ i, Degree.FredholmEquation a b (f h) i
  reg : ∀ h x, Degree.SmoothFamilyAt f h x
  islands : ∀ h, Degree.IsolatedFamilyAt a f K h

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Make an arc from smooth data. We put compactness in the form used by
localization: subsequential convergence after gauges. -/
private theorem continuation
    {a : AffineAction G X} {b : SmoothRepresentation G Y} {f : ℝ → X → Y}
    (hf : ∀ h, ∃ i, Degree.FredholmEquation a b (f h) i)
    (sm : ContDiff ℝ ∞ (Function.uncurry f))
    {u : Set X} (hu : IsOpen u) (stable : a.Stable u)
    (free : ∀ h ∈ Icc (0 : ℝ) 1, ∀ x ∈ Degree.zeros (f h) u, a.Free x)
    (compact : ∀ (h : ℕ → ℝ) (x : ℕ → X),
      (∀ n, h n ∈ Icc 0 1) → (∀ n, x n ∈ Degree.zeros (f (h n)) u) →
      ∃ p ∈ Icc (0 : ℝ) 1, ∃ y ∈ Degree.zeros (f p) u,
        ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (h ∘ s) atTop (𝓝 p) ∧
          ∃ g : ℕ → G, Tendsto (fun n => a.act (g n) (x (s n))) atTop (𝓝 y)) :
    Arc a b (fun h => f h) (fun h => Degree.zeros (f h) u) := by
  have hc : ∀ p x, Degree.SmoothFamilyAt f p x :=
    fun _ _ => .of_contDiffAt sm.contDiffAt
  let fp : I → X → Y := fun p => f p
  let K := fun p => Degree.zeros (fp p) u
  obtain ⟨i, h0⟩ := hf 0
  -- Graph of K is compact modulo gauges.
  have hcpt : IsCompact {w : I × a.OrbitSpace | w.2 ∈ a.orbitProjection '' K w.1} := by
    have := h0.aGood.metrizableSpace
    apply IsSeqCompact.isCompact
    intro w hw
    change ∀ n, ∃ x ∈ K (w n).1, a.orbitProjection x = (w n).2 at hw
    choose x hx hxq using hw
    obtain ⟨p, hp, y, hy, s, hs, ht, g, hg⟩ :=
      compact (fun n => (w n).1.val) x (fun n => (w n).1.property) hx
    refine ⟨(⟨p, hp⟩, a.orbitProjection y), ⟨y, hy, rfl⟩, s, hs, ?_⟩
    have ht' : Tendsto (fun n => (w (s n)).1) atTop (𝓝 ⟨p, hp⟩) :=
      tendsto_subtype_rng.mpr ht
    change Tendsto (fun n => ((w (s n)).1, (w (s n)).2)) _ _
    refine ht'.prodMk_nhds ?_
    simpa only [Function.comp_def, a.q_act, hxq] using
      (a.continuous_q.tendsto y).comp hg
  -- Thus K is a family of islands: upper semicontinuous; slicing by u keeps it isolated.
  have islands (p : I) : Degree.IsolatedFamilyAt a fp K p := by
    have hup := Degree.UpperCompact.of_compact_graph (k := fun h => a.orbitProjection '' K h) hcpt p
    refine
      { stable := ?_
        zero := fun _ h => h.2
        free := free p p.property
        compact := hup.1
        isolated := ?_
        isol_joint := ?_
        upper := hup }
    · intro g x hx
      obtain ⟨_, hp⟩ := hf p
      have hx0 : f p x = 0 := hx.2
      exact ⟨stable g hx.1, by
        change f p _ = 0
        rw [hp.equiv, hx0, map_zero]⟩
    · intro x hx
      filter_upwards [hu.mem_nhds hx.1] with y hy
      exact fun h => ⟨hy, h⟩
    · intro x hx
      filter_upwards [(hu.preimage continuous_snd).mem_nhds
        (show (p, x) ∈ Prod.snd ⁻¹' u from hx.1)] with w hw
      exact fun h => ⟨hw, h⟩
  exact ⟨fun p => hf p,
    fun p x => (hc p x).comp_param continuous_subtype_val.continuousAt, islands⟩

variable {a : AffineAction G X} {b : SmoothRepresentation G Y} {f : I → X → Y} {K : I → Set X}

private theorem Arc.positive (c : Arc a b f K) :
    ∀ g, Degree.PreservesOrientation a b (f 0) g ↔ Degree.PreservesOrientation a b (f 1) g := by
  obtain ⟨i, h0⟩ := c.fred 0
  exact Degree.family_positive (fun p => (Degree.family_global c.fred c.reg 0 p).mp h0) c.reg 0 1

private theorem Arc.degree (c : Arc a b f K) :
    Degree.absDegree? a b (f 0) (K 0) = Degree.absDegree? a b (f 1) (K 1) :=
  Degree.absDegree?_family c.fred c.reg c.islands 0 1

end Continuation

variable {t} {e c : InteriorProblem traceAction} {z : c.Configurations} {ue : Set e.Configurations} {U : Set (e.Configurations × c.Configurations)}

public theorem _root_.OAI.Yamabe.TorusCap.Cigar.TransmissionData.fredholm
    (D : TransmissionData t e c z ue U) (h : ℝ) :
    (e.prod c).Fredholm (transmissionCondition t) (transmissionRow t h) :=
  D.ell (transmissionCondition t) (transmissionRow t h) (valid_transmission t h) (adm_transmission t h)

private theorem smooth_equationWithTrace
    {p : BoundaryAction} {i : InteriorProblem p} (hi : i.IsEquivariantProblem)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℝ → p.TraceSpace → V} (hr : ContDiff ℝ ∞ (Function.uncurry r)) :
    ContDiff ℝ ∞ (Function.uncurry (fun h => i.equationWithTrace (r h))) := by
  have hh : ContDiff ℝ ∞ (fun x : ℝ × i.Configurations => x.1) := contDiff_fst
  have hx : ContDiff ℝ ∞ (fun x : ℝ × i.Configurations => x.2) := contDiff_snd
  have := (hi.contDiff_f.comp hx).prodMk (hr.comp (hh.prodMk (hi.contDiff_tr.comp hx)))
  exact this

public theorem along (D : TransmissionData t e c z ue U) :
    Arc ((e.prod c).constrainedAction (transmissionSubgroup t)) ((e.prod c).constrainedRepresentation (transmissionCondition t))
      (fun h => (e.prod c).equationWithTrace (transmissionRow t h)) (fun h => transmissionSolutions t e c h U) := by
  have sm := smooth_equationWithTrace (D.good.prod D.regular.good) (smooth_transmission t)
  have := continuation (f := fun h => (e.prod c).equationWithTrace (transmissionRow t h))
    (TransmissionData.fredholm D) sm D.transmission_open D.stable D.free D.compact
  exact this

public theorem _root_.OAI.Yamabe.TorusCap.Cigar.TransmissionData.isolatedSolutionLocus
    (D : TransmissionData t e c z ue U) {h : ℝ} (hh : h ∈ Set.Icc 0 1) :
    (e.prod c).IsIsolatedSolutionLocus (transmissionSubgroup t) (transmissionRow t h) U :=
  ((along D).islands ⟨h, hh⟩).toIsolatedLocus

public theorem reflect_back (D : TransmissionData t e c z ue U) (ho : OrientationReflection t e c 1) :
    OrientationReflection t e c 0 := by
  intro h g
  have he : ∀ g, transmissionPositive t e c 0 g ↔ transmissionPositive t e c 1 g := (along D).positive
  exact (he g).mpr (ho (fun k hk => (he k).mp (h k hk)) g)

/-! ## Eliminating the cap -/

public theorem _root_.OAI.Yamabe.TorusCap.Cigar.Regular.near (H : Regular t c z) :
    ∀ᶠ y in 𝓝 z, c.equation y = 0 → capRow t (c.traceMap y) = 0 →
      ∃ g, c.gaugeTrace g = 1 ∧ c.action.act g z = y := by
  have hh := (H.toKernelElimination.result H.good (valid_cap t)).near
  filter_upwards [hh] with y hy
  intro h1 h2
  exact hy (Prod.ext h1 h2)

public theorem _root_.OAI.Yamabe.TorusCap.Cigar.TransmissionData.same
    (D : TransmissionData t e c z ue U) (ho : OrientationReflection t e c 1) :
    e.count? (ChamberDegree.weakBoundaryTarget t) (ChamberDegree.weakRow t) ue = transmissionDegree? t e c 1 U := by
  have eqn : transmissionDegree? t e c 0 U = transmissionDegree? t e c 1 U := (along D).degree
  refine Eq.trans ?_ eqn
  -- At zero the rows are decoupled; use elimination of an inert factor.
  have hf := TransmissionData.fredholm D 0
  have hi := TransmissionData.isolatedSolutionLocus D (h := 0) ⟨le_rfl, zero_le_one⟩
  have hu := D.cap_unique
  have hr := reflect_back D ho
  unfold transmissionSolutions at hu
  unfold OrientationReflection transmissionPositive at hr
  unfold transmissionDegree?
  rw [transmissionRow_zero] at hf hi hu hr ⊢
  have result := D.regular.toKernelElimination.result D.regular.good (valid_cap t)
  have h := result.degree e (ChamberDegree.weakBoundaryTarget t) (ChamberDegree.weakRow t) ue U
    (parallelInclusion_injective t) D.good D.weak_fredholm hf D.weak_isolatedLocus hi D.at_reference
    (fun x y => hu (x, y)) hr
  exact h

end Yamabe.TorusCap.Cigar.TransmissionEquations

end

end OAI
