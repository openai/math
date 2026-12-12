module

public import OAI.NumberTheory.Transcendence.Curves.ComparisonSpec
public import OAI.NumberTheory.Transcendence.Curves.PeriodDefs

/-!
# Iterated integrals and the curve period field

Specifications for the direct identification with nested integrals and
generation by loop integrals (P6 loop field proposition).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic KaehlerDifferential

/-- Identification between the analytic-continuation definition
`regularWord` and ordinary nested interval integrals. -/
class IteratedComparison : Prop where
  word {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
      {ι : k →+* ℂ} {x y : Sol ι A}
      (p : Path x y) {c : ℝ → Sol ι A} (hc : PiecewiseSmooth c)
      (h : ∀ t : unitInterval, p t = c t) (l : List (List (A × A))) :
    regularWord (.mk p) (l.map (omegaExpr k)) = wordIntegral (pullCoeff c) l 1
  smooth {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
      {ι : k →+* ℂ} {x y : Sol ι A} (γ : πpath x y) :
    ∃ p : Path x y, (Path.Homotopic.Quotient.mk p = γ) ∧
      (∀ t, SmoothAt p.extend t) ∧ PiecewiseSmooth p.extend

namespace IteratedComparison
variable [IteratedComparison]

theorem mem_periods {A : Type} [CommRing A] [Algebra qbar A] [SmoothCurve qbar A]
    {x y : Sol (algebraMap qbar ℂ) A} (hx : ∀ f, x f ∈ qbar) (hy : ∀ f, y f ∈ qbar)
    (γ : πpath x y) (w : List Ω[A⁄qbar]) :
    regularWord γ w ∈ periods := by
  obtain ⟨p,rfl,-,hc⟩ := smooth γ
  obtain ⟨l,rfl⟩ : ∃ l, List.map (omegaExpr qbar) l = w :=
    by
      induction w with
      | nil => exact ⟨[],rfl⟩
      | cons a w ih =>
        obtain ⟨a,rfl⟩ := exists_omegaExpr a
        obtain ⟨w,rfl⟩ := ih
        exact ⟨a::w,rfl⟩
  exact ⟨A, inferInstance, inferInstance, inferInstance, p.extend, hc,
    by simpa using hx, by simpa using hy, l, word p hc (by simp) l⟩

/-- Exactly all generators occur. -/
theorem mem_periods_iff (z : ℂ) :
    z ∈ periods ↔
      ∃ (A : Type) (_ : CommRing A) (_ : Algebra qbar A) (_ : SmoothCurve qbar A)
        (x y : Sol (algebraMap qbar ℂ) A),
        (∀ f, x f ∈ qbar) ∧ (∀ f, y f ∈ qbar) ∧
        ∃ (γ : πpath x y) (w : List Ω[A⁄qbar]), z = regularWord γ w := by
  constructor
  · rintro ⟨A,_,_,_,c,hc,hx,hy,l,rfl⟩
    let p : Path (c 0) (c 1) := ⟨⟨_,hc.1.domRestrict⟩,rfl,rfl⟩
    exact ⟨A,_,_,inferInstance,_,_,hx,hy,.mk p,_,(word p hc (fun _ => rfl) l).symm⟩
  · rintro ⟨_,_,_,_,_,_,hx,hy,γ,w,rfl⟩
    exact mem_periods hx hy γ w

end IteratedComparison

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
open TensorProduct

theorem regularWord.mem_periods [CurveTopo] [IteratedComparison] {ι : k →+* ℂ}
    {x y : Sol ι A} (γ : πpath x y) (w)
    (hx : ∀ f, x f ∈ qbar) (hy : ∀ f, y f ∈ qbar) :
    regularWord γ w ∈ periods := by
  have hi : ∀ r, ι r ∈ qbar := fun r => x.commutes r ▸ hx _
  let := (ι.codRestrict qbar hi).toAlgebra
  let e : Sol (algebraMap qbar ℂ) (qbar ⊗[k] A) ≃ₜ Sol ι A :=
    Sol.tensorHomeomorph
  have h (p : Sol ι A) (hp : ∀ f, p f ∈ qbar) (f : qbar ⊗[k] A) : e.symm p f ∈ qbar := by
    induction f with
    | add a b ha hb => rw [map_add]; exact qbar.add_mem ha hb
    | tmul a b =>
      change Sol.extendTensor (σ := algebraMap qbar ℂ) p (a ⊗ₜ[k] b) ∈ _
      erw [Sol.extendTensor_tmul]
      exact qbar.mul_mem a.property (hp _)
  have : IsAnalyticCurve (Sol ι A) := analyticCurve
  have : IsAnalyticCurve (Sol (algebraMap qbar ℂ) (qbar ⊗[k] A)) := analyticCurve
  rw [← regularWord.homeo γ Algebra.TensorProduct.includeRight e (fun _ _ => rfl)]
  exact IteratedComparison.mem_periods (h x hx) (h y hy) _ _

theorem regularWord.mem_periodField [CurveTopo] [IteratedComparison] {ι : k →+* ℂ}
    {x y : Sol ι A} (γ : πpath x y) (w)
    (hx : ∀ f, x f ∈ qbar) (hy : ∀ f, y f ∈ qbar) :
    regularWord γ w ∈ periodField :=
  IntermediateField.subset_adjoin _ _ (regularWord.mem_periods γ w hx hy)

/-- Ordinary loop-generation assertion, P6 Proposition `prop:loop-field`.

The lower inclusion is phrased as: every field over the algebraic numbers
containing the loop comparisons also contains the period field. Matrix
coefficients are measured on the loop generators (all elements of the
fundamental group), against the word coordinates. One may choose the
de Rham basis separately at each truncation, or even a spanning family.

The upper inclusion is stronger than needed here, taking arbitrary path
integrals of regular forms over any subfield, provided endpoint values of
all functions (hence also scalars) are algebraic. -/
class OrdinaryLoopField : Prop where
  upper {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι : k →+* ℂ} {x y : Sol ι A} (γ : πpath x y) (w : List Ω[A⁄k])
    (hx : ∀ f, x f ∈ qbar) (hy : ∀ f, y f ∈ qbar) :
    regularWord γ w ∈ periodField
  lower (F : IntermediateField qbar ℂ)
    (h : ∀ (L : Line qbar), 2 ≤ (L.poles (algebraMap qbar ℂ)).card →
      ∀ (B : Cover L), GeoConn qbar B →
      ∀ x : Sol (algebraMap qbar ℂ) B, (∀ f, x f ∈ qbar) →
      ∀ n : ℕ, ∃ (α : Type) (_ : Fintype α) (ω : α → Ω[B⁄qbar]),
        Submodule.span qbar (Set.range (fun i => classOf qbar B (ω i))) = ⊤ ∧
        ∀ (γ : πpath x x) (w : List α), w.length ≤ n →
          regularWord γ (w.map ω) ∈ F) :
    periodField ≤ F

end OAI.NumberTheory.Transcendence.Curves
