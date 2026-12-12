module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Tariff
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests

/-!
# Energy and integral monodromy

Statement for *Arithmetic estimates*, §E.9. Simultaneous assertions for all cap intervals,
including convexity, W-submean and energy inequalities on both types of
domains. The matrix monodromy is integral in the coordinates in use. For
the grading inequality `grade` use quotient + preserved kernel, i.e.
coordinate grading (longer flags by iteration). One may compute after any
frame change that makes the monodromy integral; in particular use `grade`
also for preserved flags simultaneously made coordinate in such a frame.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel.CAT MeasureTheory
open scoped unitInterval
open Filter Topology

section
variable {Γ : Type} [Group Γ] {ι : Type} [Finite ι] [Digit]

/-- Representation on labels in any common band.
For the explicit formula see `StateCosts.labels`. -/
def IsIntegralRep.labels {ρ : Γ → Matrix ι ι ℤ}
    (_hρ : IsIntegralRep ρ) (R : Region) : Γ →* Equiv.Perm (Labels (R.all ι)) :=
  Classical.epsilon (fun τ => ∀ [Fintype ι] γ x, τ γ x = R.op (ρ γ) x)

/-- The induced action on the pad; intended with `IsIntegralRep` and
arena hypotheses, see `StateCosts.monodromy`. -/
def StateSpace.monodromy (A : Arena) (t : Therm) (ρ : Γ → Matrix ι ι ℤ) :
    Γ →* (StateSpace A t ι ≃ᵢ StateSpace A t ι) :=
  Classical.epsilon (fun τ => ∀ γ x, τ γ x = x.act ((ρ γ).map Int.cast))
end

section
variable [Digit] {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}
namespace StateSpace

/-- Costs and fields, in integral coordinates. The chosen primitive
is invariant under all invertible real matrices. -/
structure Counter (A : Arena) (Ω : Expo p)
    (t : Therm) (ι : Type) [Finite ι] : Prop where
  nonneg {ρ} {f : T → StateSpace A t ι} :
    Hosts Ω ρ f → 0 ≤ total Ω f
  const (x : StateSpace A t ι) :
    total Ω (fun _ => x) = 0
  restrict (R : Region) {ρ} {f : T → StateSpace A t ι} (hf : Hosts Ω ρ f) :
    A.Hosts Ω (hf.mono.labels R) (fun x => (f x).restrict (R.all ι)) ∧
    A.total Ω (fun x => (f x).restrict (R.all ι)) ≤ total Ω f
  sup {ρ} {f : T → StateSpace A t ι} (hf : Hosts Ω ρ f) :
    total Ω f = ⨆ R : Region, A.total Ω (fun x => (f x).restrict (R.all ι))
  convex {ρ} {f g : T → StateSpace A t ι} (hf : Hosts Ω ρ f) (hg : Hosts Ω ρ g) (r : I) :
    Hosts Ω ρ (fun x => chord (f x) (g x) r) ∧
    total Ω (fun x => chord (f x) (g x) r) ≤
      (1 - (r : ℝ)) * total Ω f + (r : ℝ) * total Ω g
  center {ρ} {u : T → C(Circle, StateSpace A t ι)}
      (hu : ∀ z, Hosts Ω ρ (fun x => u x z))
      (hs : ∃ d, ∀ z, Ω.Span d (fun x => u x z)) :
    Hosts Ω ρ (fun x => wCenter (u x)) ∧
    Integrable (fun z => total Ω (fun x => u x z)) circleMeasure ∧
    total Ω (fun x => wCenter (u x)) ≤
      ∫ z, total Ω (fun x => u x z) ∂circleMeasure
  frame [Fintype ι] [DecidableEq ι] {f : T → StateSpace A t ι}
      (hf : ∃ d, Ω.Span d f) (g : Matrix ι ι ℝ) (hg : g.det ≠ 0) :
    total Ω (fun x => (f x).act g) = total Ω f
  intertwine [Fintype ι] [DecidableEq ι] {ρ} {f : T → StateSpace A t ι} (hf : Hosts Ω ρ f)
      (g : Matrix ι ι ℝ) (hg : g.det ≠ 0) {τ : deck p → Matrix ι ι ℤ}
      (he : ∀ γ, (τ γ).map Int.cast * g = g * (ρ γ).map Int.cast) :
    Hosts Ω τ (fun x => (f x).act g)
  reindex {κ : Type} [Finite κ] (e : ι ≃ κ)
      {ρ} {f : T → StateSpace A t ι} (hf : Hosts Ω ρ f) :
    Hosts Ω (fun γ => Matrix.reindex e e (ρ γ)) (fun x => (f x).reindex e) ∧
    total Ω (fun x => (f x).reindex e) = total Ω f
  tensor {κ : Type} [Finite κ] {ρ τ} {f : T → StateSpace A t ι} {g : T → StateSpace A t κ}
      (hf : Hosts Ω ρ f) (hg : Hosts Ω τ g) :
    Hosts Ω (fun γ => Matrix.fromBlocks (ρ γ) 0 0 (τ γ)) (fun x => (f x).tensor (g x)) ∧
    total Ω (fun x => (f x).tensor (g x)) = total Ω f + total Ω g
  grade {κ : Type} [Finite κ] {ρ} {f : T → StateSpace A t (ι ⊕ κ)}
      (hf : Hosts Ω ρ f) (he : ∀ γ, (ρ γ).toBlocks₁₂ = 0) :
    Hosts Ω (fun γ => (ρ γ).toBlocks₁₁) (fun x => (f x).gradeQ) ∧
    Hosts Ω (fun γ => (ρ γ).toBlocks₂₂) (fun x => (f x).gradeK) ∧
    total Ω (fun x => (f x).gradeQ) + total Ω (fun x => (f x).gradeK) ≤ total Ω f
  comparison {ρ} {f g : T → StateSpace A t ι}
      (hf : Hosts Ω ρ f) (hg : Hosts Ω ρ g) :
    Hosts Ω ρ (fun x => (f x).lowOut (g x)) ∧
    Hosts Ω ρ (fun x => (f x).highOut (g x)) ∧
    total Ω (fun x => (f x).lowOut (g x)) + total Ω (fun x => (f x).highOut (g x))
      ≤ total Ω f + total Ω g
  normalized {ρ} {f g : T → StateSpace A t ι}
      (hf : Hosts Ω ρ f) (hg : Hosts Ω ρ g) :
    Hosts Ω ρ (fun x => (f x).normalizedLow (g x)) ∧
    Hosts Ω ρ (fun x => (f x).normalizedHigh (g x)) ∧
    total Ω (fun x => (f x).normalizedLow (g x)) +
      total Ω (fun x => (f x).normalizedHigh (g x)) ≤ total Ω f + total Ω g
  slice {ρ} {f : T → StateSpace A t ι} (hf : Hosts Ω ρ f) (s : t.Span) :
    Hosts Ω ρ (fun x => (f x).sliceLow s) ∧
    Hosts Ω ρ (fun x => (f x).sliceHigh s) ∧
    total Ω (fun x => (f x).sliceLow s) + total Ω (fun x => (f x).sliceHigh s) ≤ total Ω f
  shift {ρ} {f : T → StateSpace A t ι} (hf : Hosts Ω ρ f) (s : ℝ) :
    Hosts Ω ρ (fun x => (f x).shift s) ∧
    total Ω (fun x => (f x).shift s) = total Ω f
  rebase {ρ} {f : T → StateSpace A t ι} (hf : Hosts Ω ρ f)
      (t' : Therm) (h : t'.width = t.width) :
    Hosts Ω ρ (fun x => (f x).rebase t') ∧
    total Ω (fun x => (f x).rebase t') = total Ω f
  /-- Lower bound for fields on expanding bands. -/
  lower {ρ : deck p → Matrix ι ι ℤ} (hρ : IsIntegralRep ρ)
      {R : ℕ → Region} (hR : Tendsto R atTop atTop)
      {f : (n : ℕ) → T → A (Labels ((R n).all ι))} {g : T → AmbientSpace A t ι}
      (hf : ∀ n, A.Hosts Ω (hρ.labels (R n)) (f n))
      (hc : ∀ n x, ∃ s : Therm, Arena.Caps s.l s.u (f n x))
      (hs : ∃ d, ∀ n, Ω.Span d (f n))
      (hg : ∀ x, Tendsto (fun n => AmbientSpace.embed t (f n x)) atTop (𝓝 (g x)))
      (J : Region) :
    A.Hosts Ω (hρ.labels J) (fun x => (g x).restrict (J.all ι)) ∧
    ∀ b < A.total Ω (fun x => (g x).restrict (J.all ι)),
      ∀ᶠ n in atTop, b < A.total Ω (f n)

end StateSpace
end

class StateCosts : Prop where
  labels [Digit] {Γ : Type} [Group Γ] {ι : Type} [Fintype ι]
      {ρ : Γ → Matrix ι ι ℤ} (hρ : IsIntegralRep ρ) (R : Region) (γ : Γ) (x) :
    hρ.labels R γ x = R.op (ρ γ) x
  pure_backdrop [Digit] (A : Arena) [A.FlagInterpolation] [A.Fold] [A.Spry]
      (t : Therm) (ι : Type) [Finite ι] : PureSpace (AmbientSpace A t ι)
  pure_pad [Digit] (A : Arena) [A.FlagInterpolation] [A.Fold] [A.Spry]
      (t : Therm) (ι : Type) [Finite ι] : PureSpace (StateSpace A t ι)
  monodromy [Digit] (A : Arena) [A.FlagInterpolation] [A.Fold] [A.Spry]
      {t : Therm} {Γ : Type} [Group Γ] {ι : Type} [Finite ι]
      {ρ : Γ → Matrix ι ι ℤ} (hρ : IsIntegralRep ρ) (γ : Γ) :
    WMap (StateSpace.monodromy A t ρ γ) ∧
    (StateSpace.tariff A t ι).MapsTo (StateSpace.tariff A t ι) (StateSpace.monodromy A t ρ γ) ∧
    ∀ x, StateSpace.monodromy A t ρ γ x = x.act ((ρ γ).map Int.cast)
  tariffs [Digit] (A : Arena) [A.FlagInterpolation] [A.Fold] [A.Spry] (t : Therm) :
    StateSpace.GoodTariffs (StateSpace.tariff A t)
  counter [Digit] (A : Arena) [A.FlagInterpolation] [A.Fold] [A.Spry]
      {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}
      (Ω : Expo p) (t : Therm) (ι : Type) [Finite ι] :
    StateSpace.Counter A Ω t ι

attribute [instance] StateCosts.pure_backdrop StateCosts.pure_pad
end OAI.NumberTheory.Transcendence.PeriodBounds
