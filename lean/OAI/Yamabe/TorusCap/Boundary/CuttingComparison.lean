module
public import OAI.Yamabe.TorusCap.Boundary.CuttingData
public import OAI.Yamabe.TorusCap.Boundary.CuttingTriangularSystem
import Mathlib.Analysis.Calculus.Deriv.Shift
import OAI.Yamabe.TorusCap.RelativeDegreeIdentities

/-!
Comparison of the closed equation with the transmission problem obtained by cutting along a
collar.
-/

namespace OAI

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.Boundary.Cutting

open Yamabe.Manifolds Yamabe.Gauge

variable {p : BoundaryAction} {m n : ℕ} {T : Fin m → Type} {N : Fin n → Type}
  [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)]
  [∀ i, NormedAddCommGroup (N i)] [∀ i, NormedSpace ℝ (N i)]

variable (c : InteriorProblem p) (j : InteriorProblem (p.prod p))
  (cfg : c.Configurations →ᴬ[ℝ] j.Configurations) (tgt : c.EquationSpace →L[ℝ] j.EquationSpace) (gau : c.GaugeGroup →G j.GaugeGroup)
  (r : j.Configurations →ᴬ[ℝ] ∀ i, N i)
  (q : j.Configurations →ᴬ[ℝ] p.TraceSpace)
  (t : ∀ i, j.Configurations →ᴬ[ℝ] T i)
  (d : ∀ i, j.EquationSpace →L[ℝ] T i)

/-- A certificate for matching closed problem `c` with broken problem `j`.
`r` is normal jump. -/
structure CutCertificate : Prop where
  injective_configuration : Function.Injective cfg
  injective_target : Function.Injective tgt
  injective_gauge : Function.Injective gau
  tr_configuration (x) : j.traceMap (cfg x) = (c.traceMap x, c.traceMap x)
  tr_gauge (g) : j.gaugeTrace (gau g) = (c.gaugeTrace g, c.gaugeTrace g)
  configuration_act (g x) : cfg (c.action.act g x) = j.action.act (gau g) (cfg x)
  target_act (g y) : tgt (c.representation.lin g y) = j.representation.lin (gau g) (tgt y)
  chain (x) : j.equation (cfg x) = tgt (c.equation x)
  jump (x) : q x = (j.traceMap x).1 - (j.traceMap x).2
  tri : TriangularSystem cfg tgt j.equation (r.prod q) t d
  lift_gauge (x g u) : r x = 0 → j.gaugeTrace g = (u, u) → u ∈ connectedComponent 1 →
    (r (j.action.act g x) = 0 ↔ g ∈ Set.range gau)
  lift_velocity (x ξ u) : r x = 0 → j.gaugeTrace.dLie ξ = (u, u) →
    r.contLinear (j.action.velocity x ξ) = 0 → ξ ∈ Set.range gau.dLie
  adjust (i e) : ∃ ξ, j.gaugeTrace.dLie ξ = 0 ∧ ∀ x,
    r.contLinear (j.action.velocity x ξ) i = e ∧
    ∀ k < i, r.contLinear (j.action.velocity x ξ) k = 0

namespace CutCertificate

variable {c j cfg tgt gau r q t d} (h : CutCertificate c j cfg tgt gau r q t d)

include h

theorem vanish (x : c.Configurations) : r (cfg x) = 0 :=
  congrArg Prod.fst (h.tri.zero x).1

theorem trace_velocity (ξ) : j.gaugeTrace.dLie (gau.dLie ξ) =
    (c.gaugeTrace.dLie ξ, c.gaugeTrace.dLie ξ) := by
  have e : j.gaugeTrace.comp gau = c.gaugeTrace.prod c.gaugeTrace := SmoothGroupHom.ext h.tr_gauge
  have E := congrArg SmoothGroupHom.dLie e
  rw [SmoothGroupHom.dLie_comp, SmoothGroupHom.dLie_prod] at E
  exact DFunLike.congr_fun E ξ

variable (w : BoundarySubgroup p)

/-- Group map for each boundary subgroup. -/
def rho : c.Group w →G j.Group w.diag :=
  LiePullback.lift (gau.comp (c.gi w)) (c.gw w) fun g =>
    show j.gaugeTrace ((gau.comp (c.gi w)) g) = w.diag.traceHom (c.gw w g) from
      (h.tr_gauge g.fst).trans (congrArg (fun u => (u, u)) g.cond)

variable {w}

theorem rho_injective : Function.Injective (h.rho w) := by
  intro g k e
  have hs := congrArg LiePullback.snd e
  exact LiePullback.ext (h.injective_gauge (congrArg LiePullback.fst e)) hs

theorem slice_iff [ConnectedSpace w.GroupType]
    (x : j.Configurations) (g : j.Group w.diag) (hx : r x = 0) :
    r ((j.constrainedAction w.diag).act g x) = 0 ↔ g ∈ Set.range (h.rho w) := by
  have jn : w.traceHom g.snd ∈ connectedComponent 1 := by
    exact (isPreconnected_range w.traceHom.continuous).subset_connectedComponent ⟨1, map_one _⟩ ⟨_, rfl⟩
  refine (h.lift_gauge x g.fst (w.traceHom g.snd) hx g.cond jn).trans ?_
  constructor
  · rintro ⟨k, eq⟩
    have tr : c.gaugeTrace k = w.traceHom g.snd := by
      have := h.tr_gauge k
      rw [eq, g.cond] at this
      exact congrArg Prod.fst this.symm
    exact ⟨LiePullback.mk k g.snd tr, LiePullback.ext eq rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k.fst, rfl⟩

theorem shield [ConnectedSpace w.GroupType] (g : c.Group w) (v : j.Configurations)
    (hv : r.contLinear v = 0) :
    r.contLinear ((j.constrainedAction w.diag).lin (h.rho w g) v) = 0 := by
  let x := cfg 0
  have hx : r x = 0 := h.vanish _
  have hx' : r (v + x) = 0 := by rw [aff_add, hv, hx, zero_add]
  have tx := (h.slice_iff x (h.rho w g) hx).2 ⟨g, rfl⟩
  have tx' := (h.slice_iff _ (h.rho w g) hx').2 ⟨g, rfl⟩
  rw [add_comm v, AffineAction.act_add, add_comm, aff_add, tx, add_zero] at tx'
  exact tx'

theorem slice_velocity
    (x : j.Configurations) (hx : r x = 0) (ξ : Lie (j.Group w.diag))
    (hv : r.contLinear ((j.constrainedAction w.diag).velocity x ξ) = 0) :
    ξ ∈ Set.range (h.rho w).dLie := by
  rcases ξ with ⟨⟨ξ, k⟩, cond⟩
  change j.gaugeTrace.dLie ξ = w.diag.traceHom.dLie k at cond
  have cond' : j.gaugeTrace.dLie ξ = (w.traceHom.dLie k, w.traceHom.dLie k) := by
    rw [cond]
    change (w.traceHom.prod w.traceHom).dLie k = _
    rw [SmoothGroupHom.dLie_prod]; rfl
  rw [InteriorProblem.actionF_velocity_apply] at hv
  obtain ⟨η, eq⟩ := h.lift_velocity x ξ (w.traceHom.dLie k) hx cond' hv
  have tr : c.gaugeTrace.dLie η = w.traceHom.dLie k := by
    have := h.trace_velocity η
    rw [eq, cond'] at this
    exact congrArg Prod.fst this.symm
  refine ⟨⟨(η, k), tr⟩, ?_⟩
  apply Subtype.ext
  rw [rho, LiePullback.dLie_lift, SmoothGroupHom.dLie_comp]
  simp only [ContinuousLinearMap.comp_apply, InteriorProblem.gi, InteriorProblem.gw, LiePullback.dLie_fstG, LiePullback.dLie_sndG]
  exact Prod.ext eq rfl

theorem correction : Correction r (j.constrainedAction w.diag).velocity := by
  intro i e
  obtain ⟨ξ, td, hx⟩ := h.adjust i e
  have cond : j.gaugeTrace.dLie ξ = w.diag.traceHom.dLie 0 := td.trans (map_zero _).symm
  refine ⟨⟨(ξ, 0), cond⟩, fun x => ?_⟩
  rw [InteriorProblem.actionF_velocity_apply]
  exact hx x

theorem normalize (x : j.Configurations) (g₀ : j.Group w.diag) :
    ∃ g, Joined g₀ g ∧ r ((j.constrainedAction w.diag).act g x) = 0 := by
  let G := j.Group w.diag
  let a := j.constrainedAction w.diag
  refine (h.correction (w := w)).normalize (fun g => a.act g x) ?_ g₀
  intro g ξ
  refine ⟨fun s => Lie.exp G (s • ξ) * g, ?_, ?_, fun s => ?_⟩
  · simp only [zero_smul, Lie.exp_zero, one_mul]
  · exact ((Lie.continuous_exp G).comp (continuous_id.smul continuous_const)).mul continuous_const
  · let x' := a.act (Lie.exp G (s • ξ) * g) x
    have hh : HasDerivAt (fun t : ℝ => a.act (Lie.exp G (t • ξ)) x') (a.velocity x' ξ) (s - s) :=
      (sub_self s).symm ▸ a.hasDerivAt_exp_smul x' ξ
    have hd := hh.comp_sub_const s s
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    change a.act (Lie.exp G (t • ξ) * g) x = a.act _ (a.act _ x)
    rw [← AffineAction.mul_act, ← mul_assoc, ← Lie.exp_add_smul G (t - s) s ξ, sub_add_cancel]

theorem full_components [ConnectedSpace w.GroupType] (g : j.Group w.diag) :
    ∃ k, Joined g (h.rho w k) := by
  obtain ⟨g', jn, hg⟩ := h.normalize (cfg 0) g
  obtain ⟨k, rfl⟩ := (h.slice_iff _ _ (h.vanish 0)).1 hg
  exact ⟨k, jn⟩

theorem orbit_lift [ConnectedSpace w.GroupType] (x y : c.Configurations) (g : j.Group w.diag)
    (eq : (j.constrainedAction w.diag).act g (cfg x) = cfg y) :
    ∃ k, (c.constrainedAction w).act k x = y := by
  obtain ⟨k, rfl⟩ := (h.slice_iff _ g (h.vanish x)).1 (eq.symm ▸ h.vanish y)
  exact ⟨k, h.injective_configuration ((h.configuration_act k.fst x).trans eq)⟩

end CutCertificate

end Yamabe.TorusCap.Boundary.Cutting

end

end

end OAI
