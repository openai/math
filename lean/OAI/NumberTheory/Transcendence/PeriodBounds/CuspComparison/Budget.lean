module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ClassicalBounds

/-! # Spending a boundary budget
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

local notation "μ" => circleMeasure

/-- Existence of an integrable upper bound. -/
def Budget (f : Circle → ℝ) (c : ℝ) : Prop :=
  ∃ g : Circle → ℝ, Integrable g μ ∧ (∫ ζ, g ζ ∂μ) ≤ c ∧ ∀ ζ, f ζ ≤ g ζ

namespace Budget

variable {f g : Circle → ℝ} {c d : ℝ}

lemma le (h : Budget f c) (hi : Integrable f μ) : (∫ ζ, f ζ ∂μ) ≤ c := by
  obtain ⟨g,hg,m,u⟩ := h
  exact (integral_mono hi hg u).trans m

lemma integrable (h : Budget f c) (nn : ∀ x, 0 ≤ f x) (me : AEStronglyMeasurable f μ) :
    Integrable f μ := by
  obtain ⟨g,hg,_,u⟩ := h
  exact hg.mono' me (.of_forall fun x => by rw [Real.norm_of_nonneg (nn x)]; exact u x)

lemma of_integral (hi : Integrable f μ) (h : (∫ ζ, f ζ ∂μ) ≤ c) : Budget f c :=
  ⟨f,hi,h,fun _ => le_rfl⟩

lemma const (c : ℝ) : Budget (fun _ => c) c :=
  of_integral (integrable_const _) (by simp)

lemma weaken (h : Budget f c) (le : c ≤ d) : Budget f d := by
  obtain ⟨_,i,l,u⟩ := h; exact ⟨_,i,l.trans le,u⟩

lemma mono (h : Budget f c) (le : ∀ ζ, g ζ ≤ f ζ) : Budget g c := by
  obtain ⟨_,i,l,u⟩ := h; exact ⟨_,i,l,fun ζ => (le ζ).trans (u ζ)⟩

lemma add (h : Budget f c) (k : Budget g d) :
    Budget (fun x => f x + g x) (c+d) := by
  obtain ⟨a,i,l,u⟩ := h
  obtain ⟨b,j,m,v⟩ := k
  exact ⟨_,i.add j, (integral_add i j).le.trans (add_le_add l m),
    fun ζ => add_le_add (u ζ) (v ζ)⟩

lemma mul (h : Budget f c) (hd : 0 ≤ d) :
    Budget (fun x => d * f x) (d*c) := by
  obtain ⟨a,i,l,u⟩ := h
  exact ⟨_,i.const_mul d, (integral_const_mul ..).le.trans (by gcongr),
    fun ζ => mul_le_mul_of_nonneg_left (u _) hd⟩

variable {X : Type}

lemma sum {w : Circle → X → ℝ} {r : X → ℝ} (h : ∀ x, Budget (fun ζ => w ζ x) (r x))
    (s : Finset X) :
    Budget (fun ζ => ∑ x ∈ s, w ζ x) (∑ x ∈ s, r x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i).add ih

lemma avg (p : Law X) {w : Circle → X → ℝ} (h : ∀ x, Budget (fun ζ => w ζ x) c) :
    Budget (fun ζ => p.avg (w ζ)) c := by
  rw [← Law.avg_const p c]
  exact sum (fun x => (h x).mul (p.nonneg x)) p.supp

lemma event {s : Set Circle} (me : MeasurableSet s) (hd : circleMeasure.real s ≤ d) (hc : 0 ≤ c) :
    Budget (s.indicator fun _ => c) (d*c) := by
  apply of_integral ((integrable_const _).indicator me)
  rw [integral_indicator me, setIntegral_const, smul_eq_mul]
  gcongr

end Budget
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
