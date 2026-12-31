module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Gallery
public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Premium
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff

/-!
# Cashing a rating on a single appointment
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture Filter
open Rush XP _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

namespace Pulp

lemma toll_pos (P : Pulp W) (g : Face) : 0 < P.toll g :=
  Finset.prod_pos fun _ _ => P.vol_pos

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

variable (P : Pulp W) (pol : P.act.Polished)

abbrev Tariff (c : Seal.Mode) :=
  (P.film pol).Tariff (bareDepot W.bg.N.op c)

abbrev salary {I J : Type} {U : UFrame I} {V : UFrame J}
    {c : Seal.Mode} (t : P.Tariff pol c) (g : Face)
    (b : U.Branch V) (w : J → ℝ) (i : P.SeatPad U) :=
  t.collect g P.face (P.pose J) w (P.step pol b w) i

variable (g : Face) (o : P.seat.Opals) (a : ℚ)
  (c z : Seal.Mode) (s : BP.Spec (Option g)) (k : ℝ) (t : P.Tariff pol c)

/-- Desired rating: terminal score at each sufficiently large fixed width,
with one cost and uniform budget. -/
def Rating : Prop :=
  ∀ᶠ w in atTop, BP.Score c (railPath g) (P.pod pol g o a w z) s k
    (t.fee g P.face P.t w)

structure Salaried : Prop where
  premium {I J : Type} {U : UFrame I} {V : UFrame J}
      {b : U.Branch V} {w : J → ℝ} {i : P.SeatPad U} :
    b.Far w → g.Nonempty → (P.patch I).Fits ⊤ g P.face i →
    BP.Premium c (railPath g)
      ((P.seat.lights o I).gadget U g a i.data z)
      s k (P.toll g) (P.salary pol t g b w i)

variable {P pol g o a c z s k t}
  [Dust.ChartKit] [W.Installed] [W.Equipped] [RankQuotients.{0}] [PyreLaw]
  [BookLaw] [SealLaw] [Price.InitialAPI]

theorem Rating.salaried
    (r : P.Rating pol g o a c z s k t)
    (path : P.Gallery pol g o a)
    (h : P.Duty pol) :
    P.Salaried pol g o a c z s k t where
  premium {_ J} {_ _} {_ w _} far ne hi := by
    have ride := path.trip h far ne hi c z
    have endpt := far.lim.eventually r
    have take := ride.premium (z := fun j => t.fee g P.face P.t (w j))
      (s := s) (k := k) (P.toll_pos g) endpt
    exact take

end Pulp
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
