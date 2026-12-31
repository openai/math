module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Box
public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Harp
public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.Watch.Stellar.DuskStellar

/-!
# Telescope assembly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply _root_.Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup Dawnfold Dusk
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {W : Palace S} {T : Tower W.B} [T.ProductLaws]
  [LevelPolicy T.K]
variable {a : Watch W T}

variable [VelocityKit.{0}] [W.Excellent] [T.Valid] [HasPicard T.K]

variable {wanted : Visitor W T → Prop}

def FarReception (W : Palace S) (T : Tower W.B) [T.ProductLaws] [LevelPolicy T.K] [HasPicard T.K] : Prop :=
  ∀ E H, E ⊆ H → (pit W T).Multitalented H (gal W T).H → (pit W T).Tuned W.gears E W.f.tuner →
    (pit W T).Reception W.gears E W.f.tuner ((level W T).farEmb (gal W T))

theorem chorus
    [HaveDiagFlat] [RankQuotients.{0}] [HaveTrajectory] [Rates.StageAPI.{0}]
    [∀ p : Nat.Primes, Fr.API p] [∀ p : Nat.Primes, Cyc.PotentialLaw p] [Digit.ShellAPI]
    [S.InstrumentLaw] [HaveBridge]
    (star : a.Stellar) (parlor : Parlor a wanted)
    (atlas : letI := star.second; ∃ A : T.Atlas, A.Valid)
    (recn : FarReception W T) :
    Range a wanted := by
  let := star.second
  let := star.secant
  intro D z hz
  obtain ⟨E,multi,play⟩ := parlor
  choose r plays mem using fun d => play (z d) (hz d)
  let t (d) : (z d).Line (r d) := Classical.choice (Telescope.nonempty ..)
  obtain ⟨A,hA⟩ := atlas
  refine ⟨harp a t, harp_ok t A plays (fun d => (plays d).fire star.virtues) ?_⟩
  exact recn _ E (Set.range_subset_iff.mpr mem) multi (tuned_visit z r star.tuned)

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
