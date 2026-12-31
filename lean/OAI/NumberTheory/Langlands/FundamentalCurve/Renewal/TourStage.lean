module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Tour
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Stage
public import OAI.NumberTheory.Langlands.HilbRep.HilbertAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerAPI.RenewalRunnerAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.SharpTest.OptimizeStage

/-! # Tours produce stages; hence Bessel -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections ED
open scoped InnerProductSpace
open Arith

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ} {I : Type} {U : UFrame I}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}

attribute [local instance] InnerProductSpace.complexToReal

/-- Test first with x, then with M x. -/
theorem SharpTest.bessel_of_stage {V : HilbRep (TimeGroup G)} {f : Profile G}
    (H : SharpTest l m s)
    (h : ∀ {d : Type} [Fintype d] (u : (d → ℂ) →ₗ[ℂ] V),
      ∃ F A, Stage l m s V u u F A ∧ ∀ y, ‖s.vec A y‖ = ‖u y‖)
    (hf : l.RegularLSC f) :
    V.Bessel f (l.slotCost f) := by
  classical
  intro ι _ e he
  let v := Sum.elim e (fun i => f.mean V (e i))
  let u := Fintype.linearCombination ℂ v
  have eq (j : ι ⊕ ι) : u (Pi.single j 1) = v j := by
    simp [u, Fintype.linearCombination_apply, Pi.single_apply]
  let X i : ι ⊕ ι → ℂ := Pi.single (.inl i) 1
  let Y i : ι ⊕ ι → ℂ := Pi.single (.inr i) 1
  have ux i : u (X i) = e i := eq (.inl i)
  obtain ⟨F,A,k,hn⟩ := h u
  have hx : Orthonormal ℝ (u ∘ X) := (show u ∘ X = e from funext ux) ▸ he
  simpa only [ux] using H.bessel k hf X Y hx
    (fun i => by rw [ux]; exact eq (.inr i)) hn

variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
variable {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
variable {p : Passage U (fun _ => R) S} {f : Map R S}
variable [R.NeutralTensor]
variable {close : Bool}
variable {d : Type} [Fintype d]
variable {V : HilbRep (TimeGroup G)} {v : (d → ℂ) →ₗ[ℂ] V}
variable {D : Raise I m close d} {A : Diagram d S.B}

theorem Tour.stage (h : Tour p s' V v D A)
    {F} (hf : D.Renews p l' m' s' F) :
    Stage l' m' s' V v v F A where
  parade := hf.toValid
  shift := hf.shift_eq.trans h.shift
  horizontal := h.horizontal
  firm W := by rw [h.score_vec]; exact h.firm W
  pay w _ hg hp _ y := (h.test y).pay hf w hg hp _

theorem bessel_of_tour
    [VerticalAPI] [RunnerAPI] [StageAPI] [U.CI]
    (r : ScalarRunner p f l m s l' m' s')
    (tours : ∀ {d : Type} [Fintype d] (v : (d → ℂ) →ₗ[ℂ] V),
      ∃ (D : Raise I m close d), ∃ A, Tour p s' V v D A)
    {g} (hg : l.RegularLSC g) :
    V.Bessel g (l.slotCost g) := by
  obtain ⟨-, reg, cost⟩ := RunnerAPI.compat r.toRunner
  rw [cost _ hg]
  refine (StageAPI.sharp r.right r.right_valid).bessel_of_stage ?_ (reg ▸ hg)
  intro d _ v
  obtain ⟨D,A,h⟩ := tours v
  obtain ⟨F,hf⟩ := VerticalAPI.renewal r h.valid
  exact ⟨F,A,h.stage hf,h.norm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
