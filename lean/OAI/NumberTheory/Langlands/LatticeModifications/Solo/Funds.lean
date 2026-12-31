module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Stairs
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Boiler

/-!
# Station funding at a donor and at the seat
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

variable {I J : Type} {U : UFrame I} {V : UFrame J}

open XP

variable {d : Deck U} {g : Face} {a : ℚ}

namespace Seat

variable [Reamp.{0}]
variable (x : Seat W) (o : x.Opals)

lemma joined {m} :
    (x.lights o I).Joined U g m (x.dials I) :=
  .of_forall fun _ => (o.sound ..).joins _ g _

lemma funds {m}
    (age : (x.years I).Age U (x.dials I) (fun _ => S.clock.totalDim) d g m)
    (lit : (x.lights o I).LitUp U g a m S.clock.totalDim) :
    (x.lights o I).Funds U g a m (x.dials I) (fun _ => S.clock.totalDim) d := by
  refine Torches.funds_narrow _ age ?_ (x.joined o)
  obtain ⟨r,hr⟩ := lit.unary
  simpa only [Face.light, hr, Finset.sum_singleton] using lit

end Seat

namespace Donor

variable [VelocityKit.{0}]
variable (D : Donor W) (pol : D.act.Polished) (q : D.Opals) {w : I → ℝ}

lemma joined {m} :
    (D.lights pol q w).Joined U g m ((D.plate pol).buttons w) :=
  .of_forall fun _ => (q.sound W.shop (D.tailor pol)).joins _ g _

lemma funds {m}
    (age : ((D.film pol).years w).Age U ((D.plate pol).buttons w) (fun _ => S.clock.totalDim) d g m)
    (lit : (D.lights pol q w).LitUp U g a m S.clock.totalDim) :
    (D.lights pol q w).Funds U g a m ((D.plate pol).buttons w) (fun _ => S.clock.totalDim) d := by
  refine Torches.funds_narrow _ age ?_ (D.joined pol q)
  obtain ⟨r,hr⟩ := lit.unary
  simpa only [Face.light, hr, Finset.sum_singleton] using lit

end Donor
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
