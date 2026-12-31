module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Dial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.LabelLocal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Sep
public import OAI.NumberTheory.Langlands.OCRealization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HorizonLaw
public import OAI.NumberTheory.Langlands.PNT.PNTDensity

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Ringlet
open ArithmeticIntersections Arith _root_.Filter _root_.MeasureTheory Set
open scoped _root_.Topology

/-- Standing arithmetic hypotheses. Not assuming existential closure. -/
structure Ground (B : Base) : Prop where
  full : B.R.Full
  trimmed : B.R.Trimmed
  separates : ∃ D, B.R.SeparatesAbove D
  ordinary : B.Ordinary

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]

/-- Projector graphs specialize to graphs, on the reverse windows. -/
def Graphs (l : t.Label G) : Prop :=
  ∀ p ∈ t.uses, ∀ (A : Box L) w a b, a ≤ b → ∀ x : G,
    (((P.reduce p a b).bipIso ..).hom.push
      (P.sp p a b ((t.S A w).bip (t.S A w))
        (switch (l.cell A w {x}) (l.cell A w {x}ᶜ)))).IsGraph

/-- Singleton cell cost at width zero (as a quotient here). -/
def Tax (l : t.Label G) : Prop :=
  ∃ δ > 0, ∀ u : ℝ, 0 < u → u ≤ δ → ∃ C : ℝ,
    ∀ A : Box L, A.band.len = u → ∀ x : G,
      (t.S A 0).deg - (t.S A 0).d (l.cell A 0 {x}ᶜ) ≤
        ((t.mult * C * A.band.lower * A.age^2 : ℝ) : EReal)

/-- Almost sure shift rule. Written on kernels of projection to a singleton quotient.
In emitter coordinates: slot C to A, displacement -j, cell y to cell y h^(-j). -/
def Flashes (l : t.Label G) (h : ∀ p, P.Eval p → G) : Prop :=
  ∀ p ∈ t.uses, ∀ j A C w a b, Cross p j A C a b → ∀ y : G, ∀ᵐ e ∂P.law p,
    let X := (t.cross p A C w a b).push
      (l.spCell p A w a b {y * h p e ^ (-j)}ᶜ)
    let Y := l.spCell p C w a b {y}ᶜ
    e.len (X ⊔ Y).obj = e.len Y.obj

/-- Vague equidistribution; singleton version suffices. -/
def Hues (U : Set Nat.Primes) (h : ∀ p, P.Eval p → G) : Prop :=
  ∀ (y : G) (f : ℝ → ℝ), Continuous f → HasCompactSupport f →
    Tendsto (fun t => ∑' p, U.indicator
      (fun q => deltaPrime q * (P.law q).real (h q ⁻¹' {y}) *
        f (logPrime q - t)) p) atTop (𝓝 ((Nat.card G : ℝ)⁻¹ * ∫ x, f x))

/-- Continuous quotient, unramified, recovering the Frobenius class at every prime used. -/
def Recognized (U : Set Nat.Primes) (h : ∀ p, P.Eval p → G) : Prop :=
  ∃ α : AbsGal ℚ →ₜ* G, Function.Surjective α ∧
    ∀ v : FinPlace ℚ, v.p ∈ U →
      (∀ g, AbsGal.degree _ g = 1 → α (v.loc.galMap g) = 1) ∧
      ∀ᵐ e ∂P.law v.p, IsConj (h v.p e) (α (v.loc.galMap (AbsGal.aFrob _)))

/-- Proposition reverse-component. -/
def Component : Prop :=
  ∀ (B : Base), Ground B →
    ∀ {L} (t : Tape B.P L), t.Valid → t.Full → t.uses ∈ cofinite →
      ∀ {G : Type} [Group G] [Finite G]
        [TopologicalSpace G] [DiscreteTopology G]
        [MeasurableSpace G] [BorelSpace G]
        (l : t.Label G), l.Valid → Graphs l → Tax l →
          ∀ h, Flashes l h → Hues t.uses h → Recognized t.uses h

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Ringlet
