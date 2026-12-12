/-
This extends the cusp comparison argument for thermal activation in
*Arithmetic estimates* §F and *p-adic Schanuel* appendix.
-/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspLimits.LatticeAttainment
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.TrialTransfer
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.PhaseDistance

/-! # Pricing both the truncated voyages and the Lakers -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena Filter
open scoped unitInterval NNReal Topology

namespace CuspComparison
open scoped OAI.NumberTheory.Transcendence.Schanuel Classical
open StateSpace ThetaGates OAI.NumberTheory.Transcendence.MixedTate.Interpolation MeasureTheory
open OAI.Analysis.Harmonic (circleMeasure)
open scoped OAI.Analysis.Harmonic

lemma brief_compose {X Y : Type} {j : Circle → Y → Plane ℤ} {k C : ℝ}
    (h : Brief j k C) (f : X → Y) :
    Brief (fun ζ => j ζ ∘ f) k C where
  summable p := by
    simpa only [mass, Law.prob_map, Function.comp_apply] using h.summable (p.map f)
  unconditional p := by
    simpa only [mass, Law.prob_map, Function.comp_apply] using h.unconditional (p.map f)
  integrable p := by
    simpa only [Law.H_map] using h.integrable (p.map f)
  conditional p := by
    simpa only [Law.H_map] using h.conditional (p.map f)

variable {ι : Type}

def heads (j : Circle → ι → Plane ℤ) (ζ : Circle) (i : ι) :=
  knotPoint UpperHalfPlane.I 0 (j ζ i)

lemma Brief.buds {j : Circle → ι → Plane ℤ} {k C : ℝ}
    (h : Brief j k C) (p : Law ι) : Budget (fun ζ => p.H (j ζ)) (Real.log k + C) :=
  Budget.of_integral (h.integrable _) (h.conditional _)

open scoped Alphabet
variable [Fintype ι] [Digit] {A : Arena} {X S : Type} [Alphabet X]

lemma bubble (t : Therm) {j : Circle → ι → Plane ℤ} (hj : Measurable j)
    (r : (ι → Plane ℤ) → X → S) :
    Simple (fun ζ => reading A t (r (j ζ))) := by
  let pack u x := {y | r u y = r u x}
  have e u : reading A t (r u) = reading A t (pack u) := by
    apply reread_congr t.le
    · intro x y h
      unfold pack
      rw [h]
    · intro x y h
      exact (show x ∈ pack u y from h ▸ (show x ∈ pack u x from rfl))
  simp_rw [e]
  refine simple_post (c := pack ∘ j) (Set.toFinite _) ?_ (reading A t)
  exact fun d => (hj (Set.to_countable (pack ⁻¹' {d})).measurableSet).nullMeasurableSet

lemma Meter.Laws.sparkTrial [A.Fold] [ThetaGates.Edge.{1}] {m : Meter A}
    {x : ι → ℂ} {k C ε : ℝ} {j : Circle → ι → Plane ℤ}
    {r : Circle → X → S} {toll} (L : m.Laws k toll) (t : Therm)
    (h : Trial k C ε x (heads j)) (hk : 1 ≤ k) (low : ε * width X ≤ 1)
    (f : X → ι) {z : X → ℂ} (hz : ∀ p, x (f p) = (√k : ℝ) * z p)
    (hs : Simple (fun ζ => reread A t.l t.u (r ζ)))
    (enc : ∀ ζ, Refines (r ζ) (j ζ ∘ f)) (d : ℝ) :
    m.Quiet t.u (ThetaGates.center (fun ζ => reread A t.l t.u (r ζ))) z
      d (sameDay t 1 0 C 0 toll d) := by
  have eq : recast (√k) f (fun _ => 0) x = z :=
    funext fun p => by
      have : (√k:ℝ) ≠ 0 := by positivity
      simp [recast,hz,this]
  rw [← eq]
  refine L.express_trial t h hk low (Real.one_le_sqrt.mpr hk)
    (by rw [Real.sq_sqrt (by positivity), div_self (by positivity)])
    (by simp) hs ((Budget.const 0).mono (fun ζ => ?_)) d
  have hr : Refines (r ζ) (recast (√k) f (fun _ => 0) (heads j ζ)) := by
    intro p q h
    have : j ζ (f p) = j ζ (f q) := enc ζ h
    simp [recast,heads,this]
  exact hr.reads.CE_eq_zero.le

end CuspComparison
end OAI.NumberTheory.Transcendence.PeriodBounds
