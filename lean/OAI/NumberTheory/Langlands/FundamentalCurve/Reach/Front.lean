module

public import OAI.NumberTheory.Langlands.RunAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC
public import OAI.NumberTheory.Langlands.BaseDescent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Sep
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.PortAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.KitTheory.BuildAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.StageFactory.Factory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSpectrum
public import OAI.NumberTheory.Langlands.Prices
public import OAI.NumberTheory.Langlands.PortAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleOptimization
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.Base.Good
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeSource.Valid.LengthSupply

/-!
# Spine: from exact waves at a complete level to a variation stage
-/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reach

open ArithmeticIntersections Arith ED Spindle Var MatrixVolume

section
variable [Division] [Serre.Available.{0}]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {R : Arith} [Full R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}

/-- Ingredients for onward production in the alignment apparatus.
The output rank is a positive integer `d`, four times the cost `a`. -/
structure Start (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R)
    (p : TimeMode G) (d : ℕ) {a : ℝ} (ha : 1 ≤ a) : Prop where
  setup : l.RunSetup m
  valid : s.Valid
  ec : ∃ Λ, R.EC Λ
  scope : R.DescentScope
  many : ∃ v : ℕ → R.Place, Pairwise fun i j => (v i).Coprime (v j)
  sizes : AllLengths R.N
  sep : ∃ D, R.SeparatesAbove D
  window : Spindle.Window m.D
  rate : 4 * a = d
  stage : HasStage (ModeAlg.ofTimeMode p ha) m.D (ModeAlg.piOfTimeMode p ha)

end

/-- Remaining task. -/
structure Engine [Division] [Serre.Available.{0}] : Prop where
  run {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G]
      {R : Arith} [Full R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {l : t.Label G}
      {m : PrimeMotion P G} {s : Scalar R} {p : TimeMode G} {d : ℕ} [NeZero d]
      {a : ℝ} {ha : 1 ≤ a} :
    Start l m s p d ha → (m.heightRep s false).Attains p d

theorem reach [Division] [Serre.Available.{0}] [RunAPI] [HaveTapeTransfer]
    [ModesTheory.{0}] [ExactWavesTheory.{0}] [SetupPricesAPI] [Jet.SetupAPI]
    [KernelAPI] [OptimizationAPI] [VolumeGeometry] [IntegralityTheorem]
    [BaseDescentAPI] [KitTheory] [StageFactory]
    (stripe : ∀ B : Base, B.Valid → StripeReturn B.R)
    (scalar : ∀ B : Base, B.Valid → (Scalar.Valid B.scalar))
    (e : Engine) : AttainmentAPI := by
  constructor
  intro G _ _ _ _ _ B _ _ m hm p hp
  obtain ⟨t,l,h⟩ := hm.exists_runSetup
  have := h.toUnitPhase.prices.ambient
  have := stripe B inferInstance
  let M := modeMeasure m.retainedᶜ m.law
  let T : VTape B.R G := ⟨l.source,m.sample⟩
  have ph := h.toPhase
  have good : T.k.Good T.s 1 := ph.jetSetup.good
  have en : T.HasEnergy M := ph.mode_height
  have waves : Waves M := ExactWavesTheory.of_spectrum hm.spectrum
  obtain ⟨n,hn⟩ := waves.cost_nat (VTape.volumeInput good en) p
  have np : 0 < n := by exact_mod_cast (hn ▸ hp : (0 : ℝ) < n)
  have ha : 1 ≤ p.cost M := hn.symm ▸ by exact_mod_cast np
  have : NeZero (4*n) := ⟨(mul_pos (by decide) np).ne'⟩
  have nd : 4 * p.cost M = (↑(4*n : ℕ) : ℝ) := by rw [hn]; simp
  have op : m.sample.OptimizerLaws := good.optimizerLaws
  obtain ⟨W,hw,he⟩ := waves.waves p hp
  rw [nd]
  apply e.run (ha := ha) (l := l)
  refine
    { setup := h
      valid := scalar _ inferInstance
      ec := B.exists_ec
      scope := B.descentScope
      many := ?_
      sizes := good.source.allLengths_neutral
      sep := (Base.Valid.exists_good (B := B)).imp fun _ h => h.separatesAbove
      window := ⟨op.D_regular,?_⟩
      rate := nd
      stage := ?_ }
  · let i := Infinite.natEmbedding Nat.Primes
    exact ⟨fun n => B.prime (i n), fun _ _ a => B.coprime_prime (i.injective.ne a)⟩
  · intro z X x
    rw [← m.D.eval_incl]
    exact op.D_scales z (m.D.sub.incl_mem _)
  · exact StageFactory.exists_stage _ op (ModeAlg.continuous_piOfTimeMode ..)
      (ModeAlg.unit_piOfTimeMode p ha)
      (KitTheory.kit good ((VTape.valid good).wave en hp hw he) ha)

end OAI.NumberTheory.Langlands.FundamentalCurve.Reach
