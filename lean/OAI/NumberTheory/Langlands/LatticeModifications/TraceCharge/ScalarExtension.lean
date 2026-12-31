module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Journal
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wide
import OAI.NumberTheory.Langlands.Plaque.GeoPi
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canvas.Echo
import OAI.NumberTheory.Langlands.LatticeModifications.BoundedAction

/-!
# Scalar weight extension

The integrand in the RHS of Trace is continuous in state weights,
with values in the space of full weights. It pairs continuously
even with weights on the prescription side (scalar readings).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
open _root_.MeasureTheory Wall AG AG.Space
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  (l : S.Scope p)

local notation "W" => Canvas.full (l.setting Unit)
local notation "D" => Unit → MGL.AutoSpace S.n F
local notation "μ" => Plaque.Geo.μ (l.geometry.pi Unit)

/-! Integrate against full weights (adapting `../../Plaques/Kernel` for smooth ones). -/

private lemma pointwise (x y : (W).space) (d : D) :
    ‖x.val d * y.val d‖ ≤ ‖x‖ * ‖y‖ := by
  rw [norm_mul]
  exact mul_le_mul (Plaques.norm_apply_le _ _) (Plaques.norm_apply_le _ _)
    (norm_nonneg _) (norm_nonneg _)

section
variable [HaveLocale]

public lemma full_integrable (x y : (W).space) :
    Integrable (fun d : D => x.val d * y.val d) μ := by
  let := l.action
  let := Plaque.piAction l.J (MGL.AutoSpace S.n F) Unit
  have := (l.geometry_OK.pi Unit).prob
  exact Integrable.of_bound ((l.measurable_wide Unit _ x).mul
    (l.measurable_wide Unit _ y)).aestronglyMeasurable _
    (Filter.Eventually.of_forall (pointwise l x y))

public def fullPair : (W).space →L[ℂ] (W).space →L[ℂ] ℂ := by
  letI := l.action
  letI := Plaque.piAction l.J (MGL.AutoSpace S.n F) Unit
  haveI := (l.geometry_OK.pi Unit).prob
  exact (LinearMap.mk₂ ℂ (fun x y : (W).space => ∫ d : D, x.val d * y.val d ∂μ)
    (fun x y z => by
      simpa [add_mul] using integral_add (full_integrable l x z) (full_integrable l y z))
    (fun c x y => by simp [mul_assoc, integral_const_mul])
    (fun x y z => by
      simpa [mul_add] using integral_add (full_integrable l x y) (full_integrable l x z))
    (fun c x y => by simp [mul_left_comm _ c, integral_const_mul])).mkContinuous₂
      ((μ).real Set.univ) (fun x y => by
        rw [mul_assoc, mul_comm]
        exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (pointwise l x y)))

public lemma fullPair_apply (x y : (W).space) :
    fullPair l x y = ∫ d : D, x.val d * y.val d ∂μ := by rfl

@[expose] public def panelWeight (v : S.FanMap) : (W).space :=
  letI := (l.setting Unit).action
  (W).inc ((l.setting Unit).plaques.chip (v.small_panel l))

public lemma fullPair_total (v : S.FanMap) (u : (W).space) :
    fullPair l (panelWeight l v) u = total l v u := by
  let := (l.setting Unit).action
  let := l.action
  let := Plaque.piAction l.J (MGL.AutoSpace S.n F) Unit
  have m := (((l.geometry_OK.pi Unit).matches.small _).mp (v.small_panel l)).measurableSet
  rw [total, ← integral_indicator m, fullPair_apply]
  congr 1
  funext d
  change (v.panel l).indicator (fun _ => 1) d * u.val d = _
  by_cases h : d ∈ v.panel l <;> simp [h]
end

variable {l}

variable {g : Rise l Unit} {Q : (g.shape g.base).Center}
  [ChowBM (l.roster Unit).k] [Biv (Space (l.roster Unit).k)]
  [Good (pt (l.roster Unit).k)] [AG.Orientation (l.roster Unit).k]
  [MarkActionLaws (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [ChainOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [TileOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [MarkProper (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  (t : Locker.Request Q) (C : Canvas (l.setting Unit))

public theorem weighted_note [HaveLocale] (v : S.FanMap) (α : State g C) :
    fullPair l (panelWeight l v) (voice t C α) = note t v C α :=
  fullPair_total ..

variable [J.Valid (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).σ]
  [ChowPointAPI (l.roster Unit).k] [FlatBasic (l.roster Unit).k] [CycleAPI (l.roster Unit).k]
  [PostmarkAPI (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]

public theorem tone_continuous (e : Powers g)
    {a} (x : (g.shape g.base).Scroll () a) :
    Continuous (fun u => tone t C e (MarkCH.inject C.rep x u)) := by
  simp_rw [tone, MarkCH.act_inject]
  exact C.continues_echo.continuous _

/-- Continuity and linearity jointly in the weights of a list of state terms. -/
public theorem voice_weights {ι : Type} [Fintype ι] (b : ι → Item g C) :
    let f := fun u : ι → C.space => voice t C (joint C fun i => { b i with u := u i })
    Continuous f ∧ IsLinearMap ℂ f := by
  simp_rw [joint_voice]
  refine ⟨?_, ?_, ?_⟩
  · exact continuous_finsetSum _ fun i _ =>
      (tone_continuous ..).comp (continuous_apply i)
  · intro u w
    simp only [tone, Pi.add_apply, map_add, Finset.sum_add_distrib]
  · intro c u
    simp only [tone, Pi.smul_apply, map_smul, Finset.smul_sum]

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
