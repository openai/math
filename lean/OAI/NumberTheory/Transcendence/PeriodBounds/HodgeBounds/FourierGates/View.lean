module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.GateComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArchData

/-!
# Input conditions at an embedding

* `Job.Rated` through the cloud.
* Actions continuous and compatible with varying phases. Ask this
  even after forming gates by sequences of permutations, compositions
  and tensors. On the reference side ask independence of phases for
  these actions.
* Conditions here are only through-index at the one given scale and
  replica exponent. A hypothesis on continuity with uniformity *across*
  replica numbers, or an absolute convergence or evaluation condition
  at a particular cloud index or cofinitely, is separate.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation VolumeComparison Filter Topology

variable {ι K : Type}

/-- Phase compatibility for a map from sequences of phases to a fixed target
(typically cloud). Asking for actual equality, not just proximity in distance. -/
structure Fluid {Y : Type*} [TopologicalSpace Y] (u : Ultrafilter ι)
    (f : (ι → Spin) → Y) : Prop where
  continuous : Continuous (fun θ => f (fun _ => θ))
  agrees {θ} {t : ι → Spin} : Tendsto t u (𝓝 θ) → f t = f (fun _ => θ)

/-- Through-index constant. -/
def Still {Y : Type*} (f : (ι → Spin) → Y) := ∀ t t', f t = f t'

lemma Still.fluid {Y : Type*} [TopologicalSpace Y] {f : (ι → Spin) → Y}
    (h : Still f) (u : Ultrafilter ι) : Fluid u f :=
  ⟨(continuous_const (y := f (fun _ => 1))).congr fun _ => h .., fun _ => h ..⟩

variable [Field K] [OperatorBounds]

abbrev PrescribedBranch.action (a : PrescribedBranch K) (F : Pod ι) (σ : K →+* ℂ)
    {X : Reg ι} (s : Script (Fleet Bool K) X) (x : F.H X) (t : ι → Spin) : F.H X :=
  (s.eval (a.play F.b σ t)).act F.C x

/-- Compatibility of the realization of a job with phase motion. -/
structure Job.View (j : Job K) (k : ℝ) (n N : ℕ)
    (F : Pod ℕ) (σ : K →+* ℂ) : Prop where
  rated : j.Rated k n N σ F.b.U
  fluid {X : Reg ℕ} (s : Script (Fleet Bool K) X) (g : s.gates ⊆ j.A.gates)
    (x : F.H X) : Fluid F.b.U (j.action F σ s x)
  still {X : Reg ℕ} (s : Script (Fleet Bool K) X) (g : s.gates ⊆ j.D.gates)
    (x : F.H X) : Still (j.action F σ s x)

lemma Job.View.mono {j : Job K} {k : ℝ} {n N : ℕ}
    {F : Pod ℕ} {σ : K →+* ℂ} (h : j.View k n N F σ)
    (hk : 1 < k) {M : ℕ} (hN : N ≤ M) : j.View k n M F σ :=
  ⟨h.rated.mono hk hN, h.fluid, h.still⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
