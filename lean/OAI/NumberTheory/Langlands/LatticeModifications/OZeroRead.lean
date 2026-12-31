module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Recipe
public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Align
public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Singing
import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Verify
import OAI.NumberTheory.Langlands.LatticeModifications.Duration.ThinClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank
import OAI.NumberTheory.Langlands.LatticeModifications.Acoustic.PassClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PostcardsClosure
import OAI.NumberTheory.Langlands.BT.CAT

/-! # Actual readers (closure)
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace OZero

open scoped Ac
open Duration Supply ArithmeticIntersections Arith

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
  {B : Base} [B.Valid] [SlopeTensor B.R]
  {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} [(B.prime p).Central]

public theorem inscription_reader (f : Festival B P R) (hf : f.Headliner)
    (g : Encore (B.prime p)) (e : EncoreSeat (B.prime p))
    (l : S.Scope p) (y : ℕ → S.QuakeShape) :
    Reader (inscription f e l y) := by
  have := haveTrajectory
  have := haveLocale
  have := ShellProof.shellAPI
  refine verify _ _ _ _ hf
    ((hf.ready p).member _ e.actual).toValid.rankLaw (postcardsClosed l) ?_
  intro I U r A hr
  refine ⟨Acoustic.stations hf g hr, ?_⟩
  intro n ε pos H d hp hd
  have flex : Flexible r A U H d := Duration.Long.flexible hd hr (.of_forall hp)
  filter_upwards [Duration.thin hf hr (.of_forall hp) flex n ε pos] with i hi x hx
  exact (hi x hx e).2

end OZero

@[expose] public section

namespace Palace

open ArithmeticIntersections Arith OZero

variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  (W : Palace S) [W.Excellent]

def sampler (p e) (l : S.Scope p) (y : ℕ → S.QuakeShape) :
    Sampler (W.o p e).vox l y :=
  letI := W.center p
  (inscription W.f ((W.encore p).seat e) l y).deploy (W.encore_vox p e)

theorem reader (p e l y) : Reader (W.sampler p e l y) :=
  letI := W.center p
  (inscription_reader W.f W.headliner (W.encore p) _ l y).deploy (W.encore_vox p e)

end Palace

end

end OAI.NumberTheory.Langlands.LatticeModifications
