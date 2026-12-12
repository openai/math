module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.ModeSection
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.AffineHoles

/-!
# Jet semantics for sections

*Arithmetic estimates* H.4, K.3; also *p-adic Schanuel* §9. TR.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift

open SurfaceMetric TopologicalSpace
open scoped Kronecker Matrix.Norms.L2Operator

variable {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → Ω}
  {U V : Type} (r : Roof p)

/-- Local expression at x with scaling s. -/
def spool {α : Type} (x : r.T) (s : ℂ) (f : r.T → α) (z : ℂ) : α :=
  f (window r.b x (s * z))

def sizing (normed : Bool) (x y : r.T) : ℂ :=
  if normed then slip r x y else 1

def offsetStep (normed : Bool) (x y : r.T) : ℂ :=
  if normed then 1 else slip r x y

variable [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

structure OnShore (ρ : deck r.b → Matrix U U ℂ)
    (F : r.T → Matrix U V ℂ) (G : r.T → Matrix V U ℂ) : Prop where
  source (x) (s) :
    AnalyticAt ℂ (spool r x s G) 0 ∧ AnalyticAt ℂ (spool r x s F) 0
  dye_eq (d) (x) (s) (z) :
    dye d (ink r x s G) z =
      hor V d z * peel d (fun w => spool r x s G w * hor U d w)
  positive (x s d y t) : AnalyticAt ℂ (spool r y t (canvas r x s d F G)) 0
  start (x) {s} (hs : s ≠ 0) (d) :
    peel d (spool r x s (canvas r x s d F G)) = 1
  arrive (x s d y t m) :
    peel m (spool r y t (canvas r x s d F G)) = tack r x s d y t m F G
  step_eq (d m normed x y) (hs : sizing r normed x y ≠ 0) :
    let s := sizing r normed x y
    step r d m normed x y F G =
      peel d (fun z => hor U m (z - offsetStep r normed x y) *
        peel m (spool r y s (canvas r x s d F G)))
  deck_tack (γ γ' : deck r.b) (x s d y t m) :
    tack r (γ.val x) s d (γ'.val y) t m F G * (ρ γ ⊗ₖ 1) =
      (ρ γ' ⊗ₖ 1) * tack r x s d y t m F G
  deck_step (γ γ' : deck r.b) (d m normed x y) :
    step r d m normed (γ.val x) (γ'.val y) F G * (ρ γ ⊗ₖ 1) =
      (ρ γ' ⊗ₖ 1) * step r d m normed x y F G
  scaled (d m x y) (hs : slip r x y ≠ 0) :
    step r d m true x y F G =
      onModes U (stretch d (slip r x y)) * step r d m false x y F G *
      onModes U (stretch d (slip r x y)⁻¹)

structure GeometricPeriods : Prop where
  ink_eq : ∀ {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {p : S → Ω} {U V : Type} (r : Roof p) (x s) (f : r.T → Matrix U V ℂ),
    ink r x s f = expansion (spool r x s f)
  semantics : ∀ {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {p : S → Ω} {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {r : Roof p} {ρ} {P} {F : r.T → Matrix U V ℂ} {G},
    Rig r ρ P F G → OnShore r ρ F G
  inverse : ∀ (U : Type) [Fintype U] [DecidableEq U] (d : ℕ) {s : ℂ}, s ≠ 0 →
    onModes U (stretch d s) * onModes U (stretch d s⁻¹) = 1 ∧
    onModes U (stretch d s⁻¹) * onModes U (stretch d s) = 1
  anchor : ∀ {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {p : S → Ω} (r : Roof p) (x : r.T),
    0 ∈ (window r.b x).source ∧ WindowOf r.b x (window r.b x)
  peel_scale : ∀ {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {f : ℂ → Matrix U V ℂ}, AnalyticAt ℂ f 0 → ∀ (d : ℕ) (t : ℂ),
    peel d (fun z => f (t * z)) = onModes U (stretch d t) * peel d f

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
