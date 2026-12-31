module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Raise.Vertical
public import OAI.NumberTheory.Langlands.FundamentalCurve.Runner
public import OAI.NumberTheory.Langlands.FundamentalCurve.Parade
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.MotionHeight

/-!
# Vertical renewal and vector recognition

Paper 2, `fc:alignment:renew` and `fc:ht:lift`.
See `Raise.Valid` for our version of the input conditions.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith ED
open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

namespace Raise

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ} {I : Type} {U : UFrame I}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
variable [R.NeutralTensor]
variable {d : Type} [Fintype d]
variable {m : PrimeMotion P G} {close : Bool}

/-- Renewal output. -/
structure Renews
    (D : Raise I m close d) (p : Passage U (fun _ => R) S)
    (l' : t'.Label G) (m' : PrimeMotion Q G) (s' : Scalar S)
    (F : Parade Q L G d) : Prop extends F.Valid l' m' s' where
  shift_eq : F.shift = D.r
  mixed {x} {v} {a} (href : D.Reference p s' x v a)
      (w : ℝ) {g : Profile G} (hg : l'.SlotOK 0 g) (hp : 0 < g.mass) :
    g.mass * ⟪s'.vec (F.slot w g) (GaussRat.toComplex ∘ x), v⟫_ℝ =
      ∫ z, g z * a z ∂TimeGroup.kappa G

end Raise

class VerticalAPI [Division] : Prop where
  renewal
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ} {I : Type} {U : UFrame I}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
      {p : Passage U (fun _ => R) S} {f : Map R S}
      {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
      {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
      [R.NeutralTensor]
      [U.CI] (h : ScalarRunner p f l m s l' m' s')
      {close : Bool} {d : Type} [Fintype d] {D : Raise I m close d}
      (hd : D.Valid p s') :
    ∃ F, D.Renews p l' m' s' F
  lift
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ} {I : Type} {U : UFrame I}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
      {p : Passage U (fun _ => R) S} {f : Map R S}
      {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
      {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
      [R.NeutralTensor]
      [S.NeutralTensor]
      [U.CI] (h : ScalarRunner p f l m s l' m' s')
      {close : Bool} {d : Type} [Fintype d] {D : Raise I m close d}
      (hd : D.Valid p s')
      (x : d → GaussRat) (a : TimeGroup G → s'.H)
      (hc : Continuous a)
      (hn : ∀ z, ‖a z‖ ^ 2 = z.scale * D.r (Width.sq x))
      (ha : ∀ z, a z ∈ (Submodule.span ℝ
        {v | D.Reference p s' x v (fun z' => ⟪a z', v⟫_ℝ)}).topologicalClosure) :
    ∃ v : m'.height s' false, (v : s'.H) = a 1 ∧ ∀ z,
      a z = (Real.sqrt z.scale : ℂ) •
        (show m'.height s' false from (m'.heightRep s' false).ρ z⁻¹ v).val

end OAI.NumberTheory.Langlands.FundamentalCurve
