module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.EchoLimit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Tour
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceMove

/-! # Generate a tour from a beat -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections ED
open scoped InnerProductSpace
open Arith Filter Topology
attribute [local instance] InnerProductSpace.complexToReal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ} {I : Type} {U : UFrame I}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
variable {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
variable {p : Passage U (fun _ => R) S} {f : Map R S}

/-- Scalar compatibility from the runner. -/
theorem pitch_of_runner (h : ScalarRunner p f l m s l' m' s') :
    Pitch p s s' :=
  ⟨h.left_valid, h.right_valid, fun r =>
    (h.diag.some.unit_mor _).trans (h.scalar r)⟩

variable [Division] [Division.Laws] [PencilExtension.{0}]
variable [R.NeutralTensor]
variable {close : Bool}
variable {d e : Type} [Fintype d] [Fintype e]
variable {V : HilbRep (TimeGroup G)}
variable {v : (d → ℂ) →ₗ[ℂ] V}
variable {J : I → V →ₗᵢ[ℂ] s.H}
variable {D : Raise I m close d} [LiftRules p]

omit [MeasurableSpace G] [BorelSpace G]

theorem Beat.test (h : Beat U.f s V J v D) (a : Pitch p s s')
    {w : V} {B : Diagram e S.B} (y : e → GaussRat)
    (k : Matches p s s' J B (GaussRat.toComplex ∘ y) w) :
    TourTest p s' V v D w (s'.vec B (GaussRat.toComplex ∘ y)) := by
  refine ⟨fun x => ⟨?_,?_,?_⟩⟩
  · exact ⟨_,_,_,B,y,k.lands.choose_spec,k.horizontal,rfl⟩
  · exact (V.continuous_ride _).inner continuous_const
  · intro z t ht
    obtain ⟨A,hA,ha,hf,hx⟩ := (h.moved ht).matches_all a
    exact ⟨A,hA,ha,hf,
      congrArg Complex.re ((hx (GaussRat.toComplex ∘ x)).inner k a)⟩

theorem Beat.tour (h : Beat U.f s V J v D) (a : Pitch p s s') :
    ∃ A, Tour p s' V v D A ∧ ∀ x, Matches p s s' J A x (v x) := by
  obtain ⟨A,hA,ha,hf,hx⟩ := h.twist.matches_all a
  exact ⟨A, ⟨hA,h.shift,hf,ha, fun x y => (hx x).inner (hx y) a,
    fun y => h.test a y (hx _)⟩, hx⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
