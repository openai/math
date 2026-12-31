module

public import OAI.NumberTheory.Langlands.Green
public import OAI.NumberTheory.Langlands.ContactAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelArtin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval

/-!
# Local contact

In particular, as explained there, “tape with the
same Artin motions” is taken with the phase-system hypotheses including
regular separation, not a tape with bare labels.

Collecting the Green and moment results; also O9 average and thin convergence.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory ArithmeticIntersections Arith Profile TimeGroup
open scoped ENNReal Topology

/-- Sufficient condition on positive cone test representatives for
thin convergence. In particular permits compact steps supported off 1
with every endpoint off prime times. -/
structure Profile.HasSafeEndpoints {G : Type} [Group G] [MeasurableSpace G]
    [TopologicalSpace G] (b : Profile G) : Prop where
  off : 1 ∉ tsupport b
  dates : ∃ E : Set ℝ, E.Countable ∧ Disjoint E primeTimes ∧
    ∀ z : TimeGroup G, z.1.toAdd ∉ E → ContinuousAt b z

namespace Base

variable (B : Base)

/-- Uniform thin estimate. This expresses O9:ideal convergence with
`C` the fixed profile called B in that lemma. Form `D` represents
the image in the target (on its generic fiber); the second argument
of `edist` is the target tensored by the ideal (via the forms action).
Thus the distance here is exactly the numerator of Δ_*. -/
def ThinEstimate (F : GField) : Prop :=
  ∀ (x : TimeGroup F.G) (C b : Profile F.G), (∀ z, b z = scale x * C (x*z)) →
    b.HasSafeEndpoints →
    ∀ ε : ℝ, 0 < ε →
    ∃ U ∈ 𝓝 ((x, 0) : TimeGroup F.G × ℝ),
      ∀ {L} {t : Tape B.P L} {l : t.Label F.G}, l.Speaks (B.artin F) →
        ∀ {w H A}, l.BraidOK w H A C → 0 < A.mass → A.shadow ⊆ U →
        let X := l.slots.grade w H (H+A)
        0 < X.rank ∧ ∃ D ≤ X.form, X.shadow D = (l.slots.braid w H A C).range ∧
          edist D (((B.artin F).contactIdeal b).form +ᵥ X.form) ≤
            ENNReal.ofReal (X.rank * ε)

structure LocalContact : Prop extends B.MomentLaw where
  green (F : GField) {L} {t : Tape B.P L} {l : t.Label F.G} :
    l.Speaks (B.artin F) → B.GreenLaw F l
  exists_tape (F : GField) :
    ∃ L, ∃ t : Tape B.P L, ∃ l : t.Label F.G, l.Speaks (B.artin F)
  speaks (F : GField) {L} {t : Tape B.P L} {l : t.Label F.G} {n} :
    t.Full → l.PrePhase n → (∀ᶠ p in cosparse, n.h p = (B.artin F).h p) → l.Speaks (B.artin F)
  lasts (F : GField) {L} {t : Tape B.P L} {l : t.Label F.G} {w H A C} :
    l.Speaks (B.artin F) → l.BraidOK w H A C →
    ∀ i, (i = none → Disjoint (tsupport A) (tsupport C)) →
    ∃ s, 0 ≤ s ∧ ∀ e : (B.compact i).Eval, e.Done (l.slots.braid w H A C).range.quot s
  average (F : GField) {L} {t : Tape B.P L} {l : t.Label F.G} {w H A C} :
    l.Speaks (B.artin F) → l.BraidOK w H A C →
    ENNReal.ofReal (B.R.deg (l.slots.braid w H A C).range.quot) =
      ENNReal.ofReal t.mult *
        ∫⁻ a, ENNReal.ofReal (A a * scale a) *
          (∫⁻ z, ENNReal.ofReal (C (a*z)) ∂artinLambda F) ∂kappa F.G
  contact (F : GField) : (B.artin F).ContactLaw
  contract (F : GField) {b c} :
    InCone (artinLambda F) b → InCone (artinLambda F) c →
      edist ((B.artin F).contactIdeal b) ((B.artin F).contactIdeal c) ≤
        ENNReal.ofReal (∫ z, ‖b z - c z‖ ∂artinLambda F)
  check (F : GField) {b} :
    InCone (artinLambda F) b →
    let c := fun z => scale z⁻¹ * b z⁻¹
    InCone (artinLambda F) c ∧ (B.artin F).contactIdeal c = (B.artin F).contactIdeal b
  thin (F) : B.ThinEstimate F
  path {b} :
    InCone (archMean GField.qi) b →
    let c := (archSet _).indicator b
    InCone (artinLambda GField.qi) c ∧
    ((B.artin GField.qi).contactIdeal c).form =
      B.infinity.path (-(∫ z, b z ∂archMean GField.qi))

end Base
end OAI.NumberTheory.Langlands
