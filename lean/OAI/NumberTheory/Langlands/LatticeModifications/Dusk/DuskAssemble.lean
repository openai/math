module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.Watch.Stellar.DuskStellar
public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.DuskProof
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer.Stage
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSC.SC
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Multitalented.DuskRestrict

/-! # Assembling the stellar package -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dusk

open CategoryTheory.Langlands
open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable {W : Palace S} {T : Tower W.B}
variable [T.ProductLaws] [LevelPolicy T.K] [HasPicard T.K]

abbrev shell (S : FieldSetup F) : Dulcimer.Shell (config S) where
  Leg := S.Leg
  aux := S.aux
  tilt := S.tilt
  eyes := S.eyes

theorem seated_mem (d : Entry W T) [(W.B.prime d.donor.p).Central]
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)] [Subsingleton (Eval C)]
    {s : SkySample (W.B.prime d.donor.p) C}
    {V : TFun W.B.R.N (FB C)}
    {v : Vocal (W.f.rep.seq V.core) d.o.geo} {g : Take d.donor V}
    (hs : Seated W.toVestibule T d.donor s V v g) :
    d.mic v g ∈ Dulcimer.crowd T W.f (config S) (shell S) (ban S) := by
  cases hs with
  | mk x g hc =>
    exact Dulcimer.Invited.mk d.donor d.eligible d.opens d.eligible
      x.sample hc _ (g.plays _ d.small)

variable [VelocityKit.{0}] [W.Excellent]

theorem Watch.tuned (a : Watch W T) :
    (pit W T).Tuned W.gears a.box W.f.tuner where
  sponsor := by
    refine ⟨W.active, ?_, W.sponsor⟩
    rintro _ ⟨d, rfl⟩ _
    exact Atrium.active.mk d.donor.p d.donor.eval
  const := by
    refine ⟨W.f.sky.gen.pull (W.R 1), ?_⟩
    rintro _ ⟨d, rfl⟩
    exact (W.calibrated d.donor.p).thermal 1 d.donor.eval
  valid := by
    rintro _ ⟨d, rfl⟩
    exact (W.member d.donor.p d.donor.eval).toValid

variable [FieldBook] [HaveStabilizers] [SecantAPI] [HaveSC]
variable [Festival.VoucherAPI] [Concerto] [RankQuotients.{0}] [Dulcimer.FestivalLaw]
variable [T.Valid]
variable [PicardLoc T.K] [PicardLaws T.K] [PicardFinite T.K]
variable [AuthenticPolicy (config S) T.K]

theorem assemble (hr : ∃ n, S.split = W.P.K n) (m : Marking W.B) (suit : W.f.SuitableInk m) :
    ∃ a : Watch W T, a.Stellar ∧ a.InTune m := by
  have := FieldBook.absorption T
  have := FieldBook.donor T
  have := FieldBook.scope T
  have := FieldBook.hushing T
  have := HaveSC.sc T
  have := SecantAPI.laws T
  obtain ⟨a, v, ha⟩ := arrange W T m suit
  have le := AuthenticPolicy.small (config S) (K := T.K) Finset.Subset.rfl
  refine ⟨a, ?_, ha⟩
  refine {
    reaches := hr
    virtues := v
    aligned := ⟨m, suit, ha⟩
    authentic := inferInstance
    loc := inferInstance
    picard := inferInstance
    hushing := inferInstance
    finite := inferInstance
    absorption := inferInstance
    donor := inferInstance
    scope := inferInstance
    second := inferInstance
    secant := inferInstance
    le := le
    tuned := a.tuned
    forecast := ?_ }
  refine (Dulcimer.FestivalLaw.multitalented T (config S) (shell S)
    hr W.headliner Finset.Subset.rfl).subset ?_
  rintro _ ⟨d, rfl⟩
  let := W.center
  exact seated_mem d (ha d.donor).2

end OAI.NumberTheory.Langlands.LatticeModifications.Dusk
