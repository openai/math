module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.BudgetTransfer

/-! # Price of an encoded voyage
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

open ThetaGates OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open OAI.Analysis.Harmonic (circleMeasure)
open scoped OAI.Analysis.Harmonic
open scoped UpperHalfPlane
open scoped OAI.NumberTheory.Transcendence.Schanuel

def sameDay (t : Therm) (s M C E : ℝ) (toll : ℝ → ℝ) (d : ℝ) :=
  let a := max (max 1 d) (max (-t.l) t.u)
  toll a + ((2 * (packet s C M + 1) + a^2) + (t.width^2 + (E + 1)))

/-- What we need of knots on the circle for pricing. For unbounded disks
we'll make this hold using restriction to a slightly smaller disk. -/
def Trial {ι : Type} [Fintype ι] (k C ε : ℝ)
    (x : ι → ℂ) (target : Circle → ι → ℂ) : Prop :=
  ∃ (ship : ℂ → ι → ℂ) (last : Circle → ι → ℂ) (hit : Set Circle),
    ship 0 = x ∧
    DifferentiableOn ℂ ship (Metric.ball 0 1) ∧
    ThetaGates.Trace ship last ∧
    (∀ i, Budget (fun ζ => ‖last ζ i‖ ^ 2) (C*k)) ∧
    MeasurableSet hit ∧
    circleMeasure.real hitᶜ ≤ ε ∧
    ∀ ζ ∈ hit, ∀ i, dist (last ζ i) (target ζ i) ≤ Real.exp (-k)

lemma trial {ι : Type} [Fintype ι] {τ : ℍ} {β : Plane ℝ} {k C ε R : ℝ}
    {x : ι → ℂ} {v : Voyage τ β k R x} (hk : 1 ≤ k) (h : Fair v C ε) :
    Trial k C ε x (nodes v) :=
  ⟨_,_,_,v.center,v.holo,v.trace,last_budget h,v.hit_meas,h.cost,
    fun ζ s i => (v.success ζ s i).trans (lake_margin hk).le⟩

namespace Meter.Laws
open scoped Alphabet

variable [Digit] {A : Arena} [Fold A] [ThetaGates.Edge.{1}]
    {ι X S : Type} [Fintype ι] [Alphabet X]
    {τ : ℍ} {β : Plane ℝ} {k R : ℝ} {x : ι → ℂ} {C ε : ℝ}
    {v : Voyage τ β k R x} {P : ℝ} {f : X → ι} {e : X → ℂ}

lemma express_trial {target : Circle → ι → ℂ} {toll : ℝ → ℝ} {m : Meter A} (L : m.Laws k toll) (t : Therm)
    (h : Trial k C ε x target) (hk : 1 ≤ k) (low : ε * width X ≤ 1) (hp : 1 ≤ P)
    {s M E : ℝ} (hs : k/P^2 ≤ s) (b : ∀ i, ‖e i‖ ≤ M)
    {j : Circle → X → S} (hj : Simple (fun ζ => reread A t.l t.u (j ζ)))
    (ce : Budget (fun ζ => (unif X).CE (recast P f e (target ζ)) (j ζ)) E)
    (d : ℝ) :
    m.Quiet t.u (ThetaGates.center (fun ζ => reread A t.l t.u (j ζ))) (recast P f e x)
      d (sameDay t s M C E toll d) := by
  obtain ⟨ship,last,hit,cen,hol,tr,fare,mhit,cost,near⟩ := h
  intro Q _ w sw bw
  let := Fintype.ofFinite X
  have mc := Budget.avg (unif X) (recast_fare (f := f) fare hk hs b)
  nth_rw 1 [show recast P f e x = (recast P f e ∘ ship) 0 from congrArg _ cen.symm]
  unfold sameDay
  refine L.tell hk ((le_max_left ..).trans (le_max_left ..)) (neg_le.mp
      ((le_max_left ..).trans (le_max_right ..))) ((le_max_right ..).trans (le_max_right ..))
    hj (trace_comp tr (recast_lip hp)) (recast_diff.comp_differentiableOn hol) mc ?_
    (ce.add ((Budget.event mhit.compl cost (width_nonneg X)).weaken low))
    sw (fun i => (bw i).trans ((le_max_right ..).trans (le_max_left ..)))
  intro ζ
  by_cases s : ζ ∈ hit
  · rw [Set.indicator_of_notMem (show ζ ∉ hitᶜ by simpa), add_zero]
    exact ⟨_, fun i => (recast_dist hp ..).trans (near ζ s _), le_rfl⟩
  · rw [Set.indicator_of_mem (show ζ ∈ hitᶜ from s)]
    exact ⟨_, fun _ => (dist_self _).le.trans (Real.exp_pos _).le,
      le_add_of_nonneg_of_le ((unif X).CE_nonneg ..)
        (((unif X).CE_le_H ..).trans (shannon_le_width _))⟩

lemma express {toll : ℝ → ℝ} {m : Meter A} (L : m.Laws k toll) (t : Therm)
    (h : Fair v C ε) (hk : 1 ≤ k) (low : ε * width X ≤ 1) (hp : 1 ≤ P)
    {s M E : ℝ} (hs : k/P^2 ≤ s) (b : ∀ i, ‖e i‖ ≤ M)
    {j : Circle → X → S} (hj : Simple (fun ζ => reread A t.l t.u (j ζ)))
    (ce : Budget (fun ζ => (unif X).CE (recast P f e (nodes v ζ)) (j ζ)) E)
    (d : ℝ) :
    m.Quiet t.u (ThetaGates.center (fun ζ => reread A t.l t.u (j ζ))) (recast P f e x)
      d (sameDay t s M C E toll d) :=
  L.express_trial t (trial hk h) hk low hp hs b hj ce d

end Meter.Laws
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
