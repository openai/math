module

public import OAI.Yamabe.TorusCap.Boundary.OrientedMatching
import OAI.Yamabe.TorusCap.SignedEulerDegree
import OAI.Yamabe.Degree.Linearization
import OAI.Yamabe.Manifolds.SmoothGroupHom.BoundarySurjectivity
import OAI.Yamabe.Gauge.VelocityEquivariance
import OAI.Yamabe.Gauge.RegularAction
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Closed/seam comparison on an abstract trace port

A slice for the boundary action gives a partial gauge fixing on the closed
problem. With a match to the broken problem, get closed-to-broken comparison.
-/

namespace OAI

public section
noncomputable section
namespace Yamabe.TorusCap.Boundary.DegreeComparison.SliceComparison
open Set Filter Function
open scoped Topology ContDiff
open Yamabe.Manifolds Yamabe.Gauge Analysis.Hilbert

private theorem left_inverse {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [Hilbertizable F]
    (f : E →L[ℝ] F) (h : Injective f) (hc : IsClosed (range f)) :
    ∃ g : F →L[ℝ] E, LeftInverse g f := by
  obtain ⟨p, hp⟩ := Hilbertizable.closedComplemented f.range hc
  have : CompleteSpace f.range := hc.completeSpace_coe
  let e : E ≃L[ℝ] f.range := ContinuousLinearEquiv.ofBijective f.rangeRestrict
    (LinearMap.ker_eq_bot.mpr (fun _ _ hh => h (congrArg Subtype.val hh)))
    (LinearMap.range_eq_top.mpr (by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩))
  refine ⟨e.symm.toContinuousLinearMap ∘L p, fun x => ?_⟩
  change e.symm (p (e x)) = _
  rw [hp, e.symm_apply_apply]

variable {p : BoundaryAction} {w : BoundarySubgroup p}

/-- Ingredients of a trace slice at the center, with slice condition
`row u = proj (u - center) = 0`. A boundary gauge in the identity component
relating two small-slice points must come from `w.K`.
And at every point in the small slice, the gauge action is transverse
with gauge redundancy precisely `w.K`. The predicate `small` in the application
means "in the slice and sufficiently close to the center in sup norm".
No smallness of derivatives is required. -/
structure Slice (r : BoundaryTarget w) (row : p.TraceSpace → r.Target) where
  center : p.TraceSpace
  proj : p.TraceSpace →L[ℝ] r.Target
  small : p.TraceSpace → Prop
  row_eq : ∀ u, row u = proj (u - center)
  valid : r.Valid row
  traceGauge_good : p.action.toSmoothRepresentation.CompactDerivative
  conn : ConnectedSpace w.GroupType
  k_injective : Injective w.traceHom
  k_center : ∀ g, p.action.act (w.traceHom g) center = center
  k_velocity : w.traceHom.dLie.range = (p.action.velocity center).ker
  proj_equiv : ∀ g u, proj (p.action.lin (w.traceHom g) u) = r.representation.lin g (proj u)
  center_small : small center
  relOpen : ∀ u, small u → ∀ᶠ v in 𝓝 u, row v = 0 → small v
  star : ∀ u, small u → ∀ t ∈ Icc (0 : ℝ) 1, small ((1 - t) • center + t • u)
  transverse : ∀ u, small u → Surjective (proj ∘L p.action.velocity u) ∧
    ∀ ξ, proj (p.action.velocity u ξ) = 0 ↔ p.action.velocity center ξ = 0
  normalize : ∀ u, small u → ∃ f : p.TraceSpace → p.GaugeGroup,
    ContinuousAt f u ∧ f u = 1 ∧ ∀ᶠ v in 𝓝 u, small (p.action.act (f v) v)
  unique : ∀ u, small u → ∀ g ∈ connectedComponent (1 : p.GaugeGroup),
    small (p.action.act g u) → g ∈ range w.traceHom

variable {r : BoundaryTarget w} {row : p.TraceSpace → r.Target}
namespace Slice

/-! ### The partial gauge fixing -/

variable (s : Slice r row) {c : InteriorProblem p}

/-- Infinitesimal gauge trace at `u`, projected. -/
private def symbol (c : InteriorProblem p) (u : p.TraceSpace) : Lie c.GaugeGroup →L[ℝ] r.Target :=
  s.proj ∘L p.action.velocity u ∘L c.gaugeTrace.dLie

include s

private theorem gi_injective : Injective (c.gi w) := by
  intro a b h
  exact LiePullback.ext h (s.k_injective (a.cond.symm.trans ((congrArg c.gaugeTrace h).trans b.cond)))

/-- Exact sequence from transversality of the trace slice.
The Lie algebra of gauges preserving the boundary condition (fiber product
Lie algebra) injects as the kernel of the symbol. -/
private theorem symbol_split (hc : c.IsEquivariantProblem) (u : p.TraceSpace) (hu : s.small u) :
    SplitQuot (c.gi w).dLie (s.symbol c u) := by
  obtain ⟨surj, ker⟩ := s.transverse u hu
  have h : ∀ ξ, s.symbol c u ξ = 0 ↔ ∃ η, (c.gi w).dLie η = ξ := by
    intro ξ
    change s.proj (p.action.velocity u (c.gaugeTrace.dLie ξ)) = 0 ↔ _
    rw [ker]
    change _ ∈ (p.action.velocity s.center).ker ↔ _
    rw [← s.k_velocity]
    constructor
    · rintro ⟨η, hη⟩
      exact ⟨⟨(ξ, η), hη.symm⟩, LiePullback.dLie_fstG ..⟩
    · rintro ⟨η, rfl⟩
      rw [InteriorProblem.dLie_gi]
      have hη : c.gaugeTrace.dLie η.1.1 = w.traceHom.dLie η.1.2 := η.2
      exact ⟨η.1.2, hη.symm⟩
  refine ⟨?_, h, surj.comp hc.surjective⟩
  apply left_inverse _ ((c.gi w).injective_dLie s.gi_injective)
  rw [show range _ = {ξ | s.symbol c u ξ = 0} from Set.ext fun ξ => (h ξ).symm]
  exact isClosed_eq (s.symbol c u).continuous continuous_const

private theorem drow (v : p.TraceSpace) : HasFDerivAt row s.proj v :=
  (s.proj.hasFDerivAt.sub_const (s.proj s.center)).congr_of_eventuallyEq
    (Eventually.of_forall fun u => (s.row_eq u).trans (map_sub _ _ _))

private theorem surj_drow (v : p.TraceSpace) : Surjective (fderiv ℝ row v) := by
  rw [(s.drow v).fderiv]
  intro y
  obtain ⟨ξ, hξ⟩ := (s.transverse _ s.center_small).1 y
  exact ⟨p.action.velocity s.center ξ, hξ⟩

private theorem drow_velocity (hc : c.IsEquivariantProblem) (x : c.Configurations) :
    fderiv ℝ (row ∘ c.traceMap) x ∘L c.action.velocity x = s.symbol c (c.traceMap x) := by
  rw [((s.drow _).comp x (hc.contDiff_tr.differentiable (by simp) x).hasFDerivAt).fderiv]
  ext ξ
  exact congrArg s.proj (hc.velocity_tr x ξ)

/-- Imposing the slice condition is a partial gauge fixing with symbol given
at the center. The derivative-summand compactness is supplied by compact
variation of the infinitesimal gauge action on traces. -/
private theorem partialFixing (hc : c.IsEquivariantProblem) :
    PartialFixing (c.gi w) (s.symbol c s.center) c.action (r.representation.pull (c.gw w))
      (row ∘ c.traceMap) where
  split := s.symbol_split hc _ s.center_small
  good := hc.constrainedAction w
  target := r.representation.compactDerivative_of_fin.pull _
  sm := s.valid.contDiff.comp hc.contDiff_tr
  equiv := fun g x => congrArg Prod.snd (hc.equivariant s.valid g x)
  intertwine g ξ := by
    have a := p.action.velocity_act (w.traceHom g.snd) s.center (c.gaugeTrace.dLie ξ)
    rw [s.k_center] at a
    change s.proj (p.action.velocity s.center (c.gaugeTrace.dLie _)) = _
    rw [c.gaugeTrace.dLie_Ad, show c.gaugeTrace ((c.gi w) g) = _ from g.cond, a, s.proj_equiv]
    rfl
  compact x := by
    rw [s.drow_velocity hc x]
    have h := p.action.compact_velocity_sub s.traceGauge_good (c.traceMap x) s.center
    unfold symbol
    rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
    exact (h.comp_clm _).clm_comp _

/-- At a small-slice point, a path through exact sequences connects the
symbol to the actual derivative on gauge orbits. -/
private theorem segment (hc : c.IsEquivariantProblem) (x : c.Configurations)
    (hx : s.small (c.traceMap x))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    SplitQuot (c.gi w).dLie
      ((1 - t) • s.symbol c s.center +
       t • (fderiv ℝ (row ∘ c.traceMap) x ∘L c.action.velocity x)) := by
  rw [s.drow_velocity hc x]
  convert s.symbol_split hc _ (s.star _ hx t ht) using 1
  unfold symbol
  rw [p.action.velocity_line]
  ext
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, map_add, map_smul]

/-! ### Slice quotient and compactness -/

/-- A closed gauge connecting points in the small slice must be a gauge even
for the problem with slice condition imposed. -/
private theorem lift_gauge (hc : c.IsEquivariantProblem)
    (htg : ∀ g, c.gaugeTrace g ∈ connectedComponent 1)
    (x : c.Configurations) (hx : s.small (c.traceMap x)) (g : c.GaugeGroup)
    (hgx : s.small (c.traceMap (c.action.act g x))) :
    ∃ h, c.gi w h = g := by
  rw [hc.tr_action] at hgx
  obtain ⟨k, hk⟩ := s.unique _ hx _ (htg g) hgx
  exact ⟨LiePullback.mk g k hk.symm, rfl⟩

private theorem regauge (hc : c.IsEquivariantProblem) (x : c.Configurations)
    (hx : s.small (c.traceMap x)) :
    ∃ f : c.Configurations → c.Configurations,
      Tendsto f (𝓝 x) (𝓝 x) ∧
      ∀ᶠ y in 𝓝 x, s.small (c.traceMap (f y)) ∧ c.action.orbitProjection (f y) = c.action.orbitProjection y := by
  obtain ⟨a, ha, ha1, ea⟩ := s.normalize _ hx
  obtain ⟨b, hb1, hb, eb⟩ := c.gaugeTrace.exists_section_one hc.surjective
  have ctr : Tendsto c.traceMap (𝓝 x) (𝓝 (c.traceMap x)) :=
    hc.contDiff_tr.continuous.continuousAt
  have aa : Tendsto (fun y => a (c.traceMap y)) (𝓝 x) (𝓝 1) :=
    ha1 ▸ ha.tendsto.comp ctr
  have bb : Tendsto (fun y => b (a (c.traceMap y))) (𝓝 x) (𝓝 1) :=
    hb1 ▸ hb.continuousAt.tendsto.comp aa
  refine ⟨fun y => c.action.act (b (a (c.traceMap y))) y, ?_, ?_⟩
  · simpa only [c.action.one_act, Function.comp_def, id_eq] using
      c.action.continuous_act.continuousAt.tendsto.comp (bb.prodMk_nhds tendsto_id)
  · filter_upwards [ctr.eventually ea, aa.eventually eb] with y hy hy'
    refine ⟨?_, c.action.q_act ..⟩
    rw [hc.tr_action, hy']
    exact hy

/-- On sets of small-slice points, compactness mod closed gauges implies
compactness mod sliced gauges. -/
private theorem compact (hc : c.IsEquivariantProblem)
    (htg : ∀ g, c.gaugeTrace g ∈ connectedComponent 1)
    (W : Set c.Configurations) (small : ∀ x ∈ W, s.small (c.traceMap x))
    (h : IsCompact (c.action.orbitProjection '' W)) :
    IsCompact ((c.constrainedAction w).orbitProjection '' W) := by
  -- An inverse on the orbit quotient, defined wherever a small representative exists
  let rep (y : c.action.OrbitSpace) : c.Configurations := Classical.epsilon fun x => s.small (c.traceMap x) ∧ c.action.orbitProjection x = y
  let inv := (c.constrainedAction w).orbitProjection ∘ rep
  have mapConvergesOn_inv (x : c.Configurations) (hx : s.small (c.traceMap x)) : inv (c.action.orbitProjection x) = (c.constrainedAction w).orbitProjection x := by
    let y := rep (c.action.orbitProjection x)
    have hrep : s.small (c.traceMap y) ∧ c.action.orbitProjection y = c.action.orbitProjection x :=
      Classical.epsilon_spec (p := fun z => s.small (c.traceMap z) ∧ c.action.orbitProjection z = c.action.orbitProjection x) ⟨x, hx, rfl⟩
    obtain ⟨g, hg⟩ := c.action.q_eq_q.mp hrep.2
    obtain ⟨k, rfl⟩ := s.lift_gauge hc htg y hrep.1 g (hg ▸ hx)
    exact (c.constrainedAction w).q_eq_q.mpr ⟨k, hg⟩
  have hc_inv : ContinuousOn inv (c.action.orbitProjection '' W) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨f, hf, ef⟩ := s.regauge hc x (small x hx)
    apply ContinuousAt.continuousWithinAt
    unfold ContinuousAt
    rw [mapConvergesOn_inv x (small x hx)]
    refine Tendsto.mono_left ?_ (c.action.isOpenMap_q.nhds_le x)
    rw [tendsto_map'_iff]
    refine ((c.constrainedAction w).continuous_q.continuousAt.tendsto.comp hf).congr' ?_
    filter_upwards [ef] with y hy
    exact ((mapConvergesOn_inv (f y) hy.1).symm.trans (congrArg inv hy.2))
  have compact := h.image_of_continuousOn hc_inv
  have hEq : EqOn (inv ∘ c.action.orbitProjection) (c.constrainedAction w).orbitProjection W := fun _ hx => mapConvergesOn_inv _ (small _ hx)
  rwa [← image_comp, hEq.image_eq] at compact

/-- Lifting island property to a subset of small-slice solutions. -/
private theorem isolatedSolutionLocus (hc : c.IsEquivariantProblem)
    (htg : ∀ g, c.gaugeTrace g ∈ connectedComponent 1)
    {U : Set c.Configurations} (hU : Degree.IsolatedLocus c.action c.equation U)
    (W : Set c.Configurations)
    (stable : (c.constrainedAction w).Stable W)
    (zero : ∀ x ∈ W, c.equationWithTrace row x = 0)
    (sub : W ⊆ U)
    (small : ∀ x ∈ W, s.small (c.traceMap x))
    (sat : ∀ x ∈ U, ∃ g, c.action.act g x ∈ W) :
    Degree.IsolatedLocus (c.constrainedAction w) (c.equationWithTrace row) W where
  stable := stable
  zero := zero
  free x hx := (hU.free x (sub hx)).pull _ s.gi_injective
  isolated x hx := by
    filter_upwards [hU.isolated x (sub hx), hc.contDiff_tr.continuous.continuousAt.eventually
        (s.relOpen _ (small x hx))] with y h₁ h₂ hzero
    obtain ⟨hc0, hr⟩ := c.equationWithTrace_eq_zero.mp hzero
    obtain ⟨g, hg⟩ := sat y (h₁ hc0)
    obtain ⟨k, rfl⟩ := s.lift_gauge hc htg y (h₂ hr) g (small _ hg)
    exact (stable.mem_iff k _).mp hg
  compact := by
    apply s.compact hc htg W small
    convert hU.compact using 1
    refine Subset.antisymm (image_mono sub) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨g, hg⟩ := sat _ hx
    exact ⟨_, hg, c.action.q_act ..⟩

/-! ### Comparison -/

/-- Abstract version of `DegreeComparison.joint`: absolute degree comparison,
orientation reflection, signed degree comparison (the last requires
complex data on the interiors and signed jump comparison). -/
theorem joint
    {b : BoundaryTarget w.diag} {t : (p.prod p).TraceSpace → b.Target}
    (hb : b.Valid t) (rows : Cutting.Rows r b row t)
    {e p' : InteriorProblem p} (cfg : c.Configurations → e.Configurations × p'.Configurations) (gau : c.GaugeGroup → e.GaugeGroup × p'.GaugeGroup)
    (U : Set c.Configurations) (V : Set (e.Configurations × p'.Configurations))
    (hc : c.IsEquivariantProblem) (he : e.IsEquivariantProblem) (hp : p'.IsEquivariantProblem)
    (hm : Cutting.Match c (e.prod p') cfg gau)
    (hcF : ∃ n, Degree.FredholmEquation c.action c.representation c.equation n)
    (htF : (e.prod p').Fredholm b t)
    (hU : Degree.IsolatedLocus c.action c.equation U)
    (hV : (e.prod p').IsIsolatedSolutionLocus w.diag t V)
    (hext : ∀ g, ∃ g' ∈ connectedComponent g, (gau g').2 = 1)
    (hin : ∀ x ∈ U, ∃ g, row (c.traceMap (c.action.act g x)) = 0 ∧ cfg (c.action.act g x) ∈ V)
    (hout : ∀ x, c.equation x = 0 → row (c.traceMap x) = 0 →
      cfg x ∈ (e.prod p').sol t V → x ∈ U ∧ s.small (c.traceMap x))
    -- Complex structures on boundary spaces
    {jpG : ComplexStructure (Lie p.GaugeGroup)} {jpTr : ComplexStructure p.TraceSpace}
    (jw : w.ComplexData jpG) (jr : ComplexStructure r.Target) (jb : ComplexStructure b.Target)
    (projJ : ∀ u, s.proj (jpTr u) = jr (s.proj u))
    (velJ : ∀ ξ, p.action.velocity s.center (jpG ξ) = jpTr (p.action.velocity s.center ξ))
    (btJ : b.ComplexLinearRow t (jpTr.prod jpTr) jb) :
    Degree.absDegree? c.action c.representation c.equation U = (e.prod p').count? b t V ∧
      ((∀ g : (e.prod p').Group w.diag, g.fst.2 = 1 → (e.prod p').Positive b t g) →
        ∀ g, (e.prod p').Positive b t g) ∧
      (∀ (jc : c.ComplexData jpG jpTr) (je : e.ComplexData jpG jpTr) (jp : p'.ComplexData jpG jpTr),
        Cutting.OrientedMatching c (e.prod p') cfg jc (je.prod jp) →
        Degree.complexDegree c.action c.representation c.equation U jc.gaugeStructure jc.fieldStructure jc.equationStructure =
          (e.prod p').signedCount (je.prod jp) jw.diag b t jb V) := by
  let j := e.prod p'
  -- `c`: closed problem; `j`: split problem, on the product of pieces.
  -- Restriction sends sliced c-gauges to transmission gauges on j.
  have res (g : c.Group w) : ∃ h : j.Group w.diag, gau g.fst = h.fst ∧ g.snd = h.snd := by
    refine ⟨LiePullback.mk (gau g.fst) g.snd ?_, rfl, rfl⟩
    change (e.prod p').gaugeTrace (gau g.fst) = (w.traceHom g.snd, w.traceHom g.snd)
    rw [hm.tr_gauge, g.cond]
  have compress (g : c.GaugeGroup) :
      ∃ g' : c.Group w, g'.fst ∈ connectedComponent g ∧
        c.gaugeTrace g'.fst = 1 ∧ (gau g'.fst).2 = 1 := by
    obtain ⟨g', hc, he⟩ := hext g
    have ht : c.gaugeTrace g' = 1 := by
      calc
        _ = p'.gaugeTrace (gau g').2 := congrArg Prod.snd (hm.tr_gauge g').symm
        _ = _ := by rw [he, map_one]
    exact ⟨LiePullback.mk g' 1 (ht.trans (map_one w.traceHom).symm), hc, ht, he⟩
  have htg (g : c.GaugeGroup) : c.gaugeTrace g ∈ connectedComponent 1 := by
    obtain ⟨g', hh, h1, _⟩ := compress g
    rw [← h1]
    exact c.gaugeTrace.continuous.mapsTo_connectedComponent _
      (connectedComponent_eq_iff_mem.mp (connectedComponent_eq hh))
  obtain ⟨_, hcF⟩ := hcF
  -- We have two steps: closed ↔ sliced ↔ transmission.
  have fix := s.partialFixing hc
  have hbF : c.Fredholm r row := ⟨_, fix.global_fix hcF⟩
  have cmp := hm.compare _ _ _ _ s.conn rows s.valid hb hc (he.prod hp) hbF htF

  -- Sliced island: preimage of transmission island
  let W := c.sol row (cfg ⁻¹' V)
  have hw (x : c.Configurations) : x ∈ W ↔ cfg x ∈ j.sol t V :=
    and_congr Iff.rfl (hm.sol_iff rows x)
  have out (x : c.Configurations) (hx : x ∈ W) : x ∈ U ∧ s.small (c.traceMap x) :=
    let hx0 := c.equationWithTrace_eq_zero.mp hx.2
    hout x hx0.1 hx0.2 ((hw x).mp hx)
  have sub : W ⊆ U := fun _ hx => (out _ hx).1
  have small : ∀ x ∈ W, s.small (c.traceMap x) := fun _ hx => (out _ hx).2
  have sat (x : c.Configurations) (hx : x ∈ U) : ∃ g, c.action.act g x ∈ W := by
    obtain ⟨g, hs, hv⟩ := hin _ hx
    exact ⟨g, hv, c.equationWithTrace_eq_zero.mpr ⟨hU.zero _ (hU.stable g hx), hs⟩⟩
  have stable : (c.constrainedAction w).Stable W := by
    intro g x hx
    obtain ⟨h, he, _⟩ := res g
    change c.action.act g.fst x ∈ W
    rw [hw, hm.configuration_act, he]
    exact hV.stable h ((hw _).mp hx)
  have hW := s.isolatedSolutionLocus hc htg hU W stable (fun _ hx => hx.2) sub small sat

  -- Now apply partial fixing law and jump match
  have uniq (x : c.Configurations) (hx : x ∈ W) (g : c.GaugeGroup) (hg : c.action.act g x ∈ W) :=
    s.lift_gauge hc htg x (small _ hx) g (small _ hg)
  have gen (g : c.GaugeGroup) : ∃ h, c.gi w h ∈ connectedComponent g :=
    let ⟨h, hh, _⟩ := compress g
    ⟨h, hh⟩
  have seg (x : c.Configurations) (hx : x ∈ W) := s.segment hc x (small _ hx)

  refine ⟨?_, ?_, ?_⟩
  · -- absolute degree
    refine Eq.trans ?_ (cmp.count_eq V hV hW)
    exact (fix.absDegree?_eq hcF hU hW sub uniq sat gen seg).symm
  · -- orientation reflection
    -- By match, enough that sliced gauges preserve orientations.
    intro hyp
    apply cmp.all_positive.mp
    intro g
    -- Pass to full closed problem, compress, return through sliced
    -- to transmission (now with exterior support).
    apply (fix.positive_iff hcF g).mpr
    obtain ⟨g', hh, _, hext⟩ := compress g.fst
    have hg' : c.Positive r row g' := by
      obtain ⟨h, he, hs⟩ := res g'
      exact (cmp.positive _ _ he hs).mpr (hyp h (he ▸ hext))
    have hc' := (fix.positive_iff hcF g').mp hg'
    exact Eq.mp (hcF.positive_locallyConstant.apply_eq_of_isPreconnected
      isPreconnected_connectedComponent hh mem_connectedComponent) hc'
  · -- signed degree
    intro jc je jp jm
    have rJ : r.ComplexLinearRow row jpTr jr := fun v u => by rw [(s.drow v).fderiv, projJ]
    refine Eq.trans ?_ (jm _ _ _ _ s.conn rows s.valid hb hc (he.prod hp) hbF htF
      V hV hW jw jr jb rJ btJ (s.surj_drow 0))
    apply Eq.symm
    refine fix.signedDegree_eq hcF hU hW sub uniq sat gen seg jc.symbol ?_ ?_
      (jc.augmented_complex_symbol jw jr hc s.valid rJ)
    · -- inclusion of sliced gauges respects J
      intro ξ
      rw [InteriorProblem.dLie_gi, InteriorProblem.dLie_gi, jc.gauge_apply]
    · -- projection at center (slice symbol) respects J
      intro ξ
      change s.proj (p.action.velocity s.center (c.gaugeTrace.dLie (jc.gaugeStructure ξ))) = _
      rw [jc.gaugeTrace_commutes, velJ, projJ]
      rfl

end Slice

end Yamabe.TorusCap.Boundary.DegreeComparison.SliceComparison

end

end

end OAI
