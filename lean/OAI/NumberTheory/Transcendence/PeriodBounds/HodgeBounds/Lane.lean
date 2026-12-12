module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PageMatrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.FamilyTaylor
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Modes
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.OriginalSpaces
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ChangeSlot
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.EnergyBounds

/-!
# Lane syntax

Internal. *Arithmetic estimates* H/K archimedean calibration. At one fuel:
moving through joint vertices (one or several blocks), until
return to the initial vertex. Extends shortStepChain by using
actual matrices and allowing longer steps.
The Cauchy-step realization is the key.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration

open Equiv Matrix SurfaceMetric Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped UpperHalfPlane Alphabet

variable [Digit] (F : ThermalInput) (η : ℝ) (X Y : Type) [Alphabet X] [Alphabet Y]

abbrev parts (n : ℕ) (i : F.ι) := Lift.tones F.k η n (F.B i)
abbrev LoopOperators :=
  ∀ n i, Beat (pageLen F.B n i) (parts F η n i) X Y

abbrev JointRegisters (n : ℕ) := F.page n X ◇ F.page n Y

variable {X Y}

/-- Membership in this predicate is witnessed by a single cover for the
path step, through all replica numbers. Moving centers in the matrices
must have replica-independent limits with this lift. -/
def Leg {U : TopologicalSpace.Opens ℂ} (p : ℍ → U)
    (ρ : deck p →* Perm (X × Y)) (x y : ℍ) (D : ℝ)
    (A : LoopOperators F η X Y) : Prop :=
  ∃ (r : Roof p) (τ : deck r.b →* Perm (X × Y)),
    (∀ γ, τ (r.ψ γ) = ρ γ) ∧
    ∀ n, ∃ c : ℕ, 1 ≤ c ∧ (c : ℝ) ≤ D ∧
      Lift.Written F.C.mood (JointRegisters F X Y n) r (r.q x) (r.q y)
        (parts F η n) c (fun γ => AnnularComparison.pageBoth (pageLen F.B n) (τ γ)) (A n)

def beatPerm (σ : Perm (X × Y)) : LoopOperators F η X Y :=
  fun _ _ => (thump σ).pmat ℂ

variable [OriginalSpaceLaws] [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
  [AddCommGroup X] [AddCommGroup Y]

inductive Lane (t : Therm) (D ε : ℝ) :
    F.A (X × Y) → F.A (X × Y) → LoopOperators F η X Y → Prop where
  | last {x y σ} : Last t D x y σ → Lane t D ε x y (beatPerm F η σ)
  | step {U : TopologicalSpace.Opens ℂ} {p : ℍ → U} {x y : ℍ}
      {ρ} {f : ℍ → F.A (X × Y)} {A} :
      Oval t F.k D ε p ρ f →
      Edges U (p x) (p y) D F.k →
      Leg F η p ρ x y D A →
      Lane t D ε (f x) (f y) A

variable {F η} {t : Therm} {D ε : ℝ} {x y : F.A (X × Y)} {A : LoopOperators F η X Y}

lemma Lane.mono [Portage] (h : Lane F η t D ε x y A) {D' ε' : ℝ}
    (d : D ≤ D') (e : ε ≤ ε') : Lane F η t D' ε' x y A := by
  cases h with
  | last l => exact .last { l with dist_le := l.dist_le.trans d }
  | step o g l =>
    refine .step (o.mono F.k_one d e) (Portage.edges_mono g F.k_pos.le d) ?_
    obtain ⟨r,τ,u,v⟩ := l
    exact ⟨r,τ,u,fun n => (v n).imp fun _ ⟨p,q,b⟩ => ⟨p,q.trans d,b⟩⟩

lemma Lane.anchor [Arena.Facts] [Expo.FinitePricing] [ArenaPricing] [CoverDepthLaw] [F.A.Spry]
    (h : Lane F η t D ε x y A) (hot : Bool) :
    let b := F.A.anchor (X × Y) (extreme t hot)
    Lane F η t D ε b b A := by
  cases h with
  | last l =>
    refine .last ⟨caps_extreme .., caps_extreme .., l.sum, ?_⟩
    rw [run_anchor, dist_self]
    exact dist_nonneg.trans l.dist_le
  | step o g l =>
    exact .step (o.anchor (by cases hot <;> simp [extreme, t.le])
      (by cases hot <;> simp [extreme, t.le])) g l

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
