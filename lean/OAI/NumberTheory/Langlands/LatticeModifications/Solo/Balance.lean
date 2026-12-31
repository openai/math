module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Donor.Single
public import OAI.NumberTheory.Langlands.LatticeModifications.Install
public import OAI.NumberTheory.Langlands.LatticeModifications.Warehouse.Equip
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Dresser

import OAI.NumberTheory.Langlands.Low.Door.Basic
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# Equipping the donor's own seat
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

theorem Donor.independent (D : Donor W) : D.out.sys.Independent :=
  inferInstance

theorem Pulp.independent (P : Pulp W) : P.seat.sys.Independent := by
  have := P.toDonor.independent
  exact P.turn.independent

variable [W.Installed]

theorem Donor.rank (D : Donor W) : D.out.sys.op.mass = W.foundry.rank := by
  funext X
  rw [show D.out.sys.op.mass X = D.out.sys.mass X.unop from D.out.sys.mass_op X.unop]
  exact (WireSys.mass_ofCategory _ (D.out.fiber X.unop)).trans <|
    (len_gen (D.out.cast X.unop)).trans <|
    (D.act.R.door.rank_eq (D.act.emb X.unop)).trans <|
    (W.fit D.p D.e).aligned X

theorem Pulp.rank (P : Pulp W) : P.seat.sys.op.mass = W.foundry.rank :=
  (funext (P.turn.op.mass_eq)).trans P.toDonor.rank

theorem Donor.suit [W.Equipped] [Dresser] (D : Donor W) : Nonempty D.Suit := by
  have := D.independent
  exact RankDress.produce D.rank W.official.transverse W.small (W.M.cofinal W.rich)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
