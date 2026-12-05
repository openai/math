module
public import OAI.Yamabe.TorusCap.Boundary.CuttingWindow
public import OAI.Yamabe.TorusCap.Boundary.CuttingComparison
import OAI.Yamabe.Gauge.RegularAction

namespace OAI

/-!
# The seam between two pieces

If the jets realize the splitting short exact sequence, we obtain the
full triangular certificate. The inputs here consist of two windows
plus bare restriction maps. The conclusion allows also cutting the closed
gauge group (provided keeping gauges having connected trace).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.Boundary.Cutting

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Sobolev Yamabe.Boundary Jet Yamabe.Gauge Filter

variable {p : BoundaryAction}

def diffAff {X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (a : X →ᴬ[ℝ] Z) (b : Y →ᴬ[ℝ] Z) : (X × Y) →ᴬ[ℝ] Z :=
  a.comp (ContinuousLinearMap.fst ℝ X Y).toContinuousAffineMap -
    b.comp (ContinuousLinearMap.snd ℝ X Y).toContinuousAffineMap

def piAff {X : Type} {I : Type} {Z : I → Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
    (a : ∀ i, X →ᴬ[ℝ] Z i) : X →ᴬ[ℝ] ∀ i, Z i where
  toFun x i := a i x
  linear := LinearMap.pi (fun i => (a i).contLinear.toLinearMap)
  map_vadd' _ _ := funext fun i => (a i).map_vadd _ _
  cont := continuous_pi (fun i => (a i).continuous)

namespace JetTraces

variable {i i' : InteriorProblem p}
variable (a : JetTraces i) (b : JetTraces i') (f : Frame p)

def fieldMatch (x : (i.prod i').Configurations) : Prop :=
  ∀ k < M+1, a.configurationJets k x.1 = b.configurationJets k x.2

def equationMatch (y : (i.prod i').EquationSpace) : Prop :=
  ∀ k < M, a.outputJets k y.1 = b.outputJets k y.2

def gaugeMatch (g : (i.prod i').GaugeGroup) : Prop :=
  ∀ k < M+2, a.gaugeJets k g.1 = b.gaugeJets k g.2

def lieMatch (ξ : Lie (i.prod i').GaugeGroup) : Prop :=
  ∀ k < M+2, a.lieJets k ξ.1 = b.lieJets k ξ.2

def r : (i.prod i').Configurations →ᴬ[ℝ] ∀ k, NormalTrace k :=
  piAff fun k => diffAff (a.normalJet k.val) (b.normalJet k.val)

def τ (k : Fin (M+1)) : (i.prod i').Configurations →ᴬ[ℝ] TangentialTraceSpace k :=
  diffAff (a.tangentialJet k.val) (b.tangentialJet k.val)

def q : (i.prod i').Configurations →ᴬ[ℝ] p.TraceSpace :=
  f.tr.symm.toContinuousLinearMap.toContinuousAffineMap.comp (a.τ b 0)

def t (k : Fin M) : (i.prod i').Configurations →ᴬ[ℝ] TangentialTraceSpace k.succ :=
  a.τ b k.succ

def d (k : Fin M) : (i.prod i').EquationSpace →L[ℝ] TangentialTraceSpace k.succ :=
  (shift (by simp)).comp
    ((a.outputJets k).comp (ContinuousLinearMap.fst ℝ _ _) -
     (b.outputJets k).comp (ContinuousLinearMap.snd ℝ _ _))

theorem r_apply (x : (i.prod i').Configurations) (k : Fin (M+1)) :
    a.r b x k = a.normalJet k x.1 - b.normalJet k x.2 := rfl

theorem τ_apply (x : (i.prod i').Configurations) (k : Fin (M+1)) :
    a.τ b k x = a.tangentialJet k x.1 - b.tangentialJet k x.2 := rfl

theorem d_coef (y : (i.prod i').EquationSpace) (k : Fin M) :
    (a.d b k y).coef = (a.outputJets k y.1).coef - (b.outputJets k y.2).coef :=
  (coef_shift _ (a.outputJets k y.1 - b.outputJets k y.2)).trans (Modes.coef_sub _ _)

theorem τ_zero (x : (i.prod i').Configurations) : a.τ b 0 x = f.tr (a.q b f x) :=
  (f.tr.apply_symm_apply _).symm

theorem xj_eq (x : (i.prod i').Configurations) (k : Fin (M+1)) :
    a.configurationJets k x.1 = b.configurationJets k x.2 ↔ a.r b x k = 0 ∧ a.τ b k x = 0 := by
  rw [r_apply, τ_apply, sub_eq_zero, sub_eq_zero]
  constructor
  · intro h
    exact ⟨congrArg (Modes.map BoundaryFiber.normalL) h, congrArg (Modes.map BoundaryFiber.tanL) h⟩
  · rintro ⟨hn, ht⟩
    have n := congrArg Modes.coef hn
    have t := congrArg Modes.coef ht
    rw [a.normalJet_coeff, b.normalJet_coeff] at n
    rw [a.tangentialJet_coeff, b.tangentialJet_coeff] at t
    exact Modes.coef_injective (funext fun u => BoundaryFiber.ext (congrFun n u) (congrFun t u))

theorem fields (x : (i.prod i').Configurations) :
    a.fieldMatch b x ↔
      ((a.r b).prod (a.q b f)) x = 0 ∧ ∀ k, a.t b k x = 0 := by
  change _ ↔ (a.r b x, a.q b f x) = (0, 0) ∧ _
  rw [Prod.mk.injEq]
  constructor
  · intro h
    have eq := fun k : Fin (M+1) => (a.xj_eq b x k).1 (h k k.isLt)
    refine ⟨⟨funext fun k => (eq k).1, f.tr.injective ?_⟩, fun k => (eq k.succ).2⟩
    rw [← τ_zero, (eq 0).2, map_zero]; rfl
  · rintro ⟨⟨hr, hq⟩, ht⟩
    have van : ∀ k, a.τ b k x = 0 := by
      intro k
      cases k using Fin.cases with
      | zero => rw [a.τ_zero b f, hq, map_zero]; rfl
      | succ k => exact ht k
    exact fun k hk => (a.xj_eq b x ⟨k, hk⟩).2 ⟨congrFun hr _, van _⟩

theorem residuals (y : (i.prod i').EquationSpace) :
    a.equationMatch b y ↔ ∀ k, a.d b k y = 0 := by
  constructor
  · intro h k
    apply Modes.coef_injective
    rw [d_coef, h k k.isLt, sub_self, Modes.coef_zero]
  · intro h k hk
    apply Modes.coef_injective
    have eq := congrArg Modes.coef (h ⟨k, hk⟩)
    rw [d_coef, Modes.coef_zero, sub_eq_zero] at eq
    exact eq

theorem r_velocity (x : (i.prod i').Configurations) (ξ : Lie (i.prod i').GaugeGroup) (k : Fin (M+1)) :
    (a.r b).contLinear ((i.prod i').action.velocity x ξ) k =
      (a.normalJet k).contLinear (i.action.velocity x.1 ξ.1) - (b.normalJet k).contLinear (i'.action.velocity x.2 ξ.2) := by
  change (a.r b).contLinear ((i.action.external i'.action).velocity x ξ) k = _
  rw [AffineAction.external_velocity]
  rfl

theorem traceGauge_dLie (ξ : Lie (i.prod i').GaugeGroup) :
    (i.prod i').gaugeTrace.dLie ξ = (i.gaugeTrace.dLie ξ.1, i'.gaugeTrace.dLie ξ.2) := by
  change (i.gaugeTrace.prodMap i'.gaugeTrace).dLie ξ = _
  rw [SmoothGroupHom.dLie_prodMap]
  rfl

namespace TraceConditions

variable {a b f} (ha : a.TraceConditions f) (hb : b.TraceConditions f)
include ha hb

theorem q_apply (x : (i.prod i').Configurations) :
    a.q b f x = i.traceMap x.1 - i'.traceMap x.2 := by
  apply f.tr.injective
  rw [← τ_zero, τ_apply]
  change a.tangentialJet 0 x.1 - b.tangentialJet 0 x.2 = _
  rw [ha.field_trace, hb.field_trace, map_sub]

theorem ontoPair (v : (∀ k, NormalTrace k) × p.TraceSpace)
    (tt : ∀ k : Fin M, TangentialTraceSpace k.succ) :
    ∃ x, ((a.r b).prod (a.q b f)) x = v ∧ ∀ k, a.t b k x = tt k := by
  let allT : ∀ k, TangentialTraceSpace k := Fin.cases (f.tr v.2) tt
  obtain ⟨x, n, t⟩ := ha.onto v.1 allT
  obtain ⟨y, n', t'⟩ := hb.onto (fun _ => 0) (fun _ => 0)
  have nt (k) : a.r b (x, y) k = v.1 k := by
    change a.normalJet k x - b.normalJet k y = _
    rw [n, n', sub_zero]
  have st (k) : a.τ b k (x, y) = allT k := by
    change a.tangentialJet k x - b.tangentialJet k y = _
    rw [t, t', sub_zero]
  have z : a.q b f (x, y) = v.2 := f.tr.injective
    ((a.τ_zero b f _).symm.trans (st 0))
  exact ⟨(x, y), Prod.ext (funext nt) z, fun k => st k.succ⟩

theorem advance (x : (i.prod i').Configurations) (k : Fin M)
    (hx : ((a.r b).prod (a.q b f)) x = 0)
    (ht : ∀ j < k, a.t b j x = 0) :
    a.d b k ((i.prod i').equation x) = a.t b k x := by
  have hr : a.r b x = 0 := congrArg Prod.fst hx
  have hq : a.q b f x = 0 := congrArg Prod.snd hx
  have van (l : Fin (M+1)) (hl : l.val ≤ k.val) : a.τ b l x = 0 := by
    cases l using Fin.cases with
    | zero => rw [a.τ_zero b f, hq, map_zero]; rfl
    | succ j => exact ht j hl
  have hm : Jet.MatchingJets (M+1) (k.val+1) a.side (a.fieldsOnCollar x.1) b.side (b.fieldsOnCollar x.2) := by
    refine ⟨ha.field_regular _, hb.field_regular _, by omega, fun l hl => ?_⟩
    have hlm : l < M+1 := by omega
    rw [← ha.field_jet_coeff _ _ hlm, ← hb.field_jet_coeff _ _ hlm]
    exact congrArg Modes.coef ((a.xj_eq b x ⟨l, hlm⟩).2
      ⟨congrFun hr _, van _ (Nat.le_of_lt_succ hl)⟩)
  apply Modes.coef_injective
  rw [d_coef, t, τ_apply, Modes.coef_sub, ha.output_jet_coeff _ _ k.isLt, hb.output_jet_coeff _ _ k.isLt,
    ha.coefT _ _ k.succ.isLt, hb.coefT _ _ k.succ.isLt]
  exact funext fun u => (ha.evolution _).jump (hb.evolution _) k.isLt hm u

theorem normal (x : (i.prod i').Configurations) :
    a.r b x = 0 ↔ Jet.MatchingJets (M+1) (M+1) a.side (a.normalField x.1) b.side (b.normalField x.2) := by
  constructor
  · intro h
    refine ⟨ha.regN _, hb.regN _, le_rfl, fun k hk => ?_⟩
    rw [← ha.coefN _ _ hk, ← hb.coefN _ _ hk]
    exact congrArg Modes.coef
      (sub_eq_zero.mp (show a.normalJet k x.1 - b.normalJet k x.2 = 0 from congrFun h ⟨k, hk⟩))
  · intro h
    funext k
    rw [r_apply, Pi.zero_apply, sub_eq_zero]
    apply Modes.coef_injective
    rw [ha.coefN _ _ k.isLt, hb.coefN _ _ k.isLt]
    exact h.agrees k k.isLt

theorem matrix (g : (i.prod i').GaugeGroup) :
    a.gaugeMatch b g ↔ Jet.MatchingJets (M+2) (M+2) a.side (a.gaugesOnCollar g.1) b.side (b.gaugesOnCollar g.2) := by
  constructor
  · intro h
    refine ⟨ha.gauge_regular _, hb.gauge_regular _, le_rfl, fun k hk => ?_⟩
    rw [← ha.gauge_jet_coeff _ _ hk, ← hb.gauge_jet_coeff _ _ hk, h k hk]
  · intro h k hk
    apply Modes.coef_injective
    rw [ha.gauge_jet_coeff _ _ hk, hb.gauge_jet_coeff _ _ hk]
    exact h.agrees k hk

theorem liftG (x : (i.prod i').Configurations) (g : (i.prod i').GaugeGroup)
    (diag : i.gaugeTrace g.1 = i'.gaugeTrace g.2) (hx : a.r b x = 0)
    (hx' : a.r b ((i.prod i').action.act g x) = 0) :
    a.gaugeMatch b g := by
  refine (ha.matrix hb g).2 ((ha.gauge x.1 g.1).lift (hb.gauge x.2 g.2)
    (ha.gauge_regular _) (hb.gauge_regular _) ?_
    ((ha.normal hb x).1 hx) ((ha.normal hb _).1 hx'))
  rw [← ha.gauge_jet_coeff _ _ (Nat.succ_pos _), ← hb.gauge_jet_coeff _ _ (Nat.succ_pos _),
    ha.gauge_trace, hb.gauge_trace, diag]

theorem preserve (x : (i.prod i').Configurations) (g : (i.prod i').GaugeGroup)
    (hx : a.r b x = 0) (hg : a.gaugeMatch b g) (hi : a.gaugeMatch b g⁻¹) :
    a.r b ((i.prod i').action.act g x) = 0 :=
  (ha.normal hb _).2
    ((ha.gauge x.1 g.1).preserves (hb.gauge x.2 g.2)
      (ha.inv _) (hb.inv _) f.injective ((ha.matrix hb g).1 hg)
      ((ha.matrix hb g⁻¹).1 hi) ((ha.normal hb x).1 hx) (ha.regN _) (hb.regN _))

theorem liftL (x : (i.prod i').Configurations) (ξ : Lie (i.prod i').GaugeGroup)
    (diag : i.gaugeTrace.dLie ξ.1 = i'.gaugeTrace.dLie ξ.2)
    (hx : a.r b x = 0) (hv : (a.r b).contLinear ((i.prod i').action.velocity x ξ) = 0) :
    a.lieMatch b ξ := by
  have ht : coeff a.side (a.lieFieldsOnCollar ξ.1) 0 = coeff b.side (b.lieFieldsOnCollar ξ.2) 0 := by
    rw [← ha.lie_jet_coeff _ _ (Nat.succ_pos _), ← hb.lie_jet_coeff _ _ (Nat.succ_pos _),
      ha.lie_trace, hb.lie_trace, diag]
  have hw : Jet.MatchingJets (M+1) (M+1) a.side (a.normalVariation x.1 ξ.1) b.side (b.normalVariation x.2 ξ.2) := by
    refine ⟨ha.regV .., hb.regV .., le_rfl, fun k hk => ?_⟩
    rw [← ha.coefV _ _ _ hk, ← hb.coefV _ _ _ hk]
    have h := congrFun hv ⟨k, hk⟩
    rw [r_velocity, Pi.zero_apply, sub_eq_zero] at h
    exact congrArg Modes.coef h
  have hm := (ha.velocity _ _).lift (hb.velocity _ _) (ha.lie_regular _) (hb.lie_regular _)
    ht ((ha.normal hb x).1 hx) hw
  intro k hk
  apply Modes.coef_injective
  rw [ha.lie_jet_coeff _ _ hk, hb.lie_jet_coeff _ _ hk]
  exact hm.agrees k hk

omit hb in
theorem adjustPair (b : JetTraces i') (k : Fin (M+1)) (e : NormalTrace k) :
    ∃ ξ : Lie (i.prod i').GaugeGroup, (i.prod i').gaugeTrace.dLie ξ = 0 ∧ ∀ x,
      (a.r b).contLinear ((i.prod i').action.velocity x ξ) k = e ∧
      ∀ l < k, (a.r b).contLinear ((i.prod i').action.velocity x ξ) l = 0 := by
  obtain ⟨ξ, t, h⟩ := ha.adjust k e
  refine ⟨(ξ, 0), ?_, fun x => ?_⟩
  · rw [traceGauge_dLie]
    exact Prod.ext t (map_zero _)
  have eq (l : Fin (M+1)) : (a.r b).contLinear ((i.prod i').action.velocity x (ξ, 0)) l =
      (a.normalJet l).contLinear (i.action.velocity x.1 ξ) := by
    rw [r_velocity]
    simp only [map_zero, sub_zero]
  simp only [eq]
  exact h x.1

end TraceConditions

variable (c : InteriorProblem p)
  (cfg : c.Configurations →ᴬ[ℝ] (i.prod i').Configurations) (tgt : c.EquationSpace →L[ℝ] (i.prod i').EquationSpace) (gau : c.GaugeGroup →G (i.prod i').GaugeGroup)

/-- The restriction maps splice together the windows: they preserve
the gauge problem data and have image exactly given by matching jets. -/
structure Splice : Prop where
  injective_configuration : Function.Injective cfg
  injective_target : Function.Injective tgt
  injective_gauge : Function.Injective gau
  tr_configuration (x) : (i.prod i').traceMap (cfg x) = (c.traceMap x, c.traceMap x)
  tr_gauge (g) : (i.prod i').gaugeTrace (gau g) = (c.gaugeTrace g, c.gaugeTrace g)
  configuration_act (g x) : cfg (c.action.act g x) = (i.prod i').action.act (gau g) (cfg x)
  target_act (g y) : tgt (c.representation.lin g y) = (i.prod i').representation.lin (gau g) (tgt y)
  chain (x) : (i.prod i').equation (cfg x) = tgt (c.equation x)
  rangeX (x) : x ∈ Set.range cfg ↔ a.fieldMatch b x
  rangeY (y) : y ∈ Set.range tgt ↔ a.equationMatch b y
  rangeG (g) : g ∈ Set.range gau ↔ a.gaugeMatch b g
  rangeL (ξ) : ξ ∈ Set.range gau.dLie ↔ a.lieMatch b ξ

variable {a b f c cfg tgt gau} {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [Analysis.Hilbert.Hilbertizable (Lie G)]

theorem Splice.cutCertificate (s : Splice a b c cfg tgt gau)
    (ha : a.TraceConditions f) (hb : b.TraceConditions f)
    (incl : G →G c.GaugeGroup)
    (inj : Function.Injective incl)
    (surj : Function.Surjective incl.dLie)
    (lift : ∀ u, c.gaugeTrace u ∈ connectedComponent 1 → ∃ v, incl v = u) :
    CutCertificate (c.cut incl) (i.prod i') cfg tgt (gau.comp incl)
      (a.r b) (a.q b f) (a.t b) (a.d b) where
  injective_configuration := s.injective_configuration
  injective_target := s.injective_target
  injective_gauge := s.injective_gauge.comp inj
  tr_configuration := s.tr_configuration
  tr_gauge g := s.tr_gauge (incl g)
  configuration_act g := s.configuration_act (incl g)
  target_act g := s.target_act (incl g)
  chain := s.chain
  jump := ha.q_apply hb
  tri := {
    fields := fun x => (s.rangeX x).trans (a.fields b f x)
    residuals := fun y => (s.rangeY y).trans (a.residuals b y)
    onto := ha.ontoPair hb
    next := ha.advance hb
  }
  adjust := ha.adjustPair b
  lift_gauge x g u hx diag joined := by
    constructor
    · intro hx'
      have both : i.gaugeTrace g.1 = i'.gaugeTrace g.2 :=
        (congrArg Prod.fst diag).trans (congrArg Prod.snd diag).symm
      obtain ⟨g, rfl⟩ := (s.rangeG g).2 (ha.liftG hb x g both hx hx')
      have tr : c.gaugeTrace g = u := congrArg Prod.fst ((s.tr_gauge g).symm.trans diag)
      obtain ⟨v, rfl⟩ := lift g (tr.symm ▸ joined)
      exact ⟨v, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ha.preserve hb x _ hx ((s.rangeG _).1 ⟨incl g, rfl⟩)
        ((s.rangeG _).1 ⟨(incl g)⁻¹, map_inv gau _⟩)
  lift_velocity x ξ u hx diag hv := by
    rw [traceGauge_dLie, Prod.mk.injEq] at diag
    obtain ⟨ξ, rfl⟩ := (s.rangeL ξ).2 (ha.liftL hb x ξ (diag.1.trans diag.2.symm) hx hv)
    obtain ⟨ξ, rfl⟩ := surj ξ
    rw [SmoothGroupHom.dLie_comp]
    exact ⟨ξ, rfl⟩

end JetTraces
end Yamabe.TorusCap.Boundary.Cutting

end

end

end OAI
