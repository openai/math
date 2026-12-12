module

public import OAI.NumberTheory.Transcendence.Curves.PeriodDefs
import OAI.NumberTheory.Transcendence.Curves.Integrals.Piecewise

/-!
# Coordinates and integrability in the raw definition of periods
-/

public section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Coefficient

open Curves MeasureTheory

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
variable {σ : k →+* ℂ}

theorem pullCoeff_integrable {c : ℝ → Sol σ A}
    (hc : PiecewiseSmooth c) (a : List (A × A)) :
    IntervalIntegrable (pullCoeff c a) volume 0 1 := by
  obtain ⟨_,n,t,h0,h1,h⟩ := hc
  rw [← h0, ← h1]
  exact IntervalIntegrable.trans_iterate (fun i hi =>
    Curves.pullCoeff_integrable (h i hi).1 (h i hi).2 a)

lemma continuousOn_word {c : ℝ → Sol σ A} (hc : PiecewiseSmooth c) (w) :
    ContinuousOn (wordIntegral (pullCoeff c) w) (Set.uIcc 0 1) := by
  induction w with
  | nil => exact continuousOn_const
  | cons a w ih =>
    exact intervalIntegral.continuousOn_primitive_interval'
      ((pullCoeff_integrable hc a).mul_continuousOn ih) Set.left_mem_uIcc

/-- The integrals in the recursive definition exist in the measure-theoretic sense
in the application in `periods` (and generally along piecewise smooth paths). -/
theorem intervalIntegrable_word {c : ℝ → Sol σ A} (hc : PiecewiseSmooth c) (a w)
    {x : ℝ} (hx : x ∈ Set.uIcc 0 1) :
    IntervalIntegrable (fun s => pullCoeff c a s * wordIntegral (pullCoeff c) w s)
      volume 0 x :=
  ((pullCoeff_integrable hc a).mul_continuousOn (continuousOn_word hc w)).mono_set
    (Set.uIcc_subset_uIcc Set.left_mem_uIcc hx)

theorem piecewiseSmooth_iff_coordinates {ι : Type} (g : ι → A)
    (hg : Algebra.adjoin k (Set.range g) = ⊤) (c : ℝ → Sol σ A) :
    PiecewiseSmooth c ↔ ContinuousOn c (Set.Icc 0 1) ∧
      ∃ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t n = 1 ∧
        ∀ i, i < n → t i < t (i+1) ∧
          ∀ j, ContDiffOn ℝ 1 (fun s => c s (g j)) (Set.Icc (t i) (t (i+1))) := by
  constructor
  · rintro ⟨hc,n,t,h0,hn,h⟩
    exact ⟨hc,n,t,h0,hn, fun i hi => ⟨(h i hi).1,fun _ => (h i hi).2 _⟩⟩
  · rintro ⟨hc,n,t,h0,hn,h⟩
    refine ⟨hc,n,t,h0,hn, fun i hi => ⟨(h i hi).1,fun a => ?_⟩⟩
    have ha : a ∈ Algebra.adjoin k (Set.range g) := by rw [hg]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem _ ha => obtain ⟨j,rfl⟩ := ha; exact (h i hi).2 j
    | algebraMap => simp_rw [Sol.commutes]; exact contDiffOn_const
    | add _ _ _ _ hx hy => simp_rw [map_add]; exact hx.add hy
    | mul _ _ _ _ hx hy => simp_rw [map_mul]; exact hx.mul hy

theorem coordinates_embed {ι : Type} (g : ι → A)
    (hg : Algebra.adjoin k (Set.range g) = ⊤) :
    Topology.IsEmbedding (fun x : Sol σ A => fun i => x (g i)) := by
  have h (a : A) : ∃ p : (ι → ℂ) → ℂ, Continuous p ∧
      ∀ x : Sol σ A, p (fun i => x (g i)) = x a := by
    have ha : a ∈ Algebra.adjoin k (Set.range g) := by rw [hg]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem _ ha => obtain ⟨i,rfl⟩ := ha; exact ⟨_,continuous_apply i, fun _ => rfl⟩
    | algebraMap r => exact ⟨fun _ => σ r,continuous_const, fun _ => (Sol.commutes _ _).symm⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨p,hp,ep⟩ := hx
      obtain ⟨q,hq,eq⟩ := hy
      exact ⟨_,hp.add hq, fun _ => by simp [ep,eq]⟩
    | mul _ _ _ _ hx hy =>
      obtain ⟨p,hp,ep⟩ := hx
      obtain ⟨q,hq,eq⟩ := hy
      exact ⟨_,hp.mul hq, fun _ => by simp [ep,eq]⟩
  choose p hp ep using h
  refine .of_comp (continuous_pi (fun i => Sol.continuous_apply _))
    (continuous_pi hp) ?_
  convert Sol.isEmbedding (ι := σ) (A := A) using 1
  exact funext fun x => funext fun a => ep a x

theorem rational_point (x : Sol σ A) :
    (∀ f, x f ∈ Set.range σ) ↔ ∃ y : A →ₐ[k] k, ∀ f, σ (y f) = x f := by
  constructor
  · intro h
    choose y hy using h
    exact ⟨{ toFun := y
             map_one' := σ.injective (by simp [hy])
             map_zero' := σ.injective (by simp [hy])
             map_mul' := fun _ _ => σ.injective (by simp [hy])
             map_add' := fun _ _ => σ.injective (by simp [hy])
             commutes' := fun _ => σ.injective (by simp [hy]) }, hy⟩
  · rintro ⟨y,h⟩ f
    exact ⟨_,h f⟩

theorem algebraic_point {A : Type} [CommRing A] [Algebra qbar A]
    (x : Sol (algebraMap qbar ℂ) A) :
    (∀ f, x f ∈ qbar) ↔ ∃ y : A →ₐ[qbar] qbar, ∀ f, (y f : ℂ) = x f := by
  refine Iff.trans ?_ (rational_point x)
  refine forall_congr' fun _ => ⟨fun h => ⟨⟨_,h⟩,rfl⟩, ?_⟩
  rintro ⟨⟨y,h⟩,e⟩
  exact (show y = _ from e) ▸ h

end OAI.NumberTheory.Transcendence.CurvePeriods.Coefficient
