module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PressMark.Card

/-! # Statement: thin jets and response inequalities (fc:orb:thin) -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.PressMark

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {W : WireClass R}

open _root_.MeasureTheory TimeGroup

/-- The rank measure of a grade at a test. Integral over the full group with colors. -/
def tally (t : Tape P L) (a b : Profile G) (f : TimeGroup G → ℝ) : ℝ :=
  t.mult * ∫ z, ((b - a : Profile G) z) * f z ∂(kappa G)

/-- Thin increment near the coset `zK`. -/
def Thin (K : Subgroup (TimeGroup G)) (a b : Profile G)
    (U : Set (TimeGroup G)) (c : ℝ) (z : TimeGroup G) : Prop :=
  ∀ᵐ y ∂(kappa G), (b - a : Profile G) y ≠ 0 →
    (b - a : Profile G) y ≤ c ∧ ∃ k ∈ K, y * (z*k)⁻¹ ∈ U

/-- Support of the increment. -/
def Within (V : Set (TimeGroup G)) (a b : Profile G) : Prop :=
  ∀ᵐ y ∂(kappa G), (b - a : Profile G) y ≠ 0 → y ∈ V

/-- The broad grades read points at translates in `V`, with cosets of `K` as centers. -/
structure Sound (T : HStage R W) (l : t.Label G) (s : Sample P G)
    (K : Subgroup (TimeGroup G)) (V : Set (TimeGroup G))
    (act : TimeGroup G → Point T.H → Point T.H) : Prop where
  approx (M : T.H.C) (ε : ℝ) (he : 0 < ε) :
    ∃ U ∈ 𝓝 1, ∃ c : ℝ, 0 < c ∧
      ∀ {w a b}, Step l K w a b → ∀ z ∈ V, Thin K a b U c z → ∀ x : Point T.H,
        let r := ((T.slots l).grade w a b).rank
        |x ((T.jet T l s w a b).c M) - r * act z x M| ≤ r * ε
  approx_arrow {M N : T.H.C} [IsBundle N] (f : Mor M N) (ε : ℝ) (he : 0 < ε) :
    ∃ U ∈ 𝓝 1, ∃ c : ℝ, 0 < c ∧
      ∀ {w a b}, Step l K w a b → ∀ z ∈ V, Thin K a b U c z → ∀ x : Point T.H,
        let r := ((T.slots l).grade w a b).rank
        |x.arrow ((T.jet T l s w a b).c.map f) - r * (act z x).arrow f| ≤ r * ε
  half (M : T.H.C) (x : Point T.H) (pos : 0 < x M) :
    ∃ U ∈ 𝓝 1, ∃ c : ℝ, 0 < c ∧
      ∀ {w a b}, Step l K w a b → Thin K a b U c 1 →
        ((T.slots l).grade w a b).rank * x M / 2 ≤ x ((T.jet T l s w a b).c M)
  integral (M : T.H.C) {w a b} : Step l K w a b → Within V a b → ∀ x : Point T.H,
    x ((T.jet T l s w a b).c M) ≤ tally t a b (fun z => act z x M)
  integral_arrow {M N : T.H.C} [IsBundle N] (f : Mor M N) {w a b} :
    Step l K w a b → Within V a b → ∀ x : Point T.H,
      tally t a b (fun z => (act z x).arrow f) ≤ x.arrow ((T.jet T l s w a b).c.map f)

end OAI.NumberTheory.Langlands.FundamentalCurve.PressMark
