module
public import OAI.NumberTheory.Langlands.LatticeModifications.StageRight.Rig
public import OAI.NumberTheory.Langlands.Zoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Cross
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Coin
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Gauge
public import OAI.NumberTheory.Langlands.Price.Factor
public import OAI.NumberTheory.Langlands.ActionA.Functor

/-! # An act in a studio -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.StageRight
open DG _root_.CategoryTheory Windrow
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable [Db.Law]
    {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
    {S : Store} {W : Stock A S}
    {ι : Type} {U : Studio ι} {J : Graph} {j : J.Map U.seed}
    {L : Lab ι} {m : Seal.Mode}

abbrev Box (W : Stock A S) : Heart where
  C := W.C

abbrev ink (W : Stock A S) := (Box W).coin

structure Key (z : W.A.Zoom (len A)) where
  metal : Play (Db W.C) A
  coherent : metal.Coherent
  factor (a) : (Db.price W.C).Factor (Db.price W.C) (metal.obj a).ob (len A a)
  fromHeart : Nonempty (z.act.ModData metal.action (ink W).rise)
  lower : metal.action.ModData z.act (ink W).H0

namespace Rig

variable (r : Rig W j)

abbrev gauge (L m) : U.Gauge L m (Box W) := ⟨r.view, ink W⟩
abbrev Start (L m) := (r.gauge L m).Ready

end Rig

variable {r : Rig W j} {z : W.A.Zoom (len A)}

local notation "G" => r.gauge L m
local notation "V" => Scene.sec (U.stage L) m
local notation "g" => Scene.gen (U.stage L) m
local notation "X" => fun x => Graph.Rep.obj g (j.obj x)

@[implicit_reducible]
def follow {C D E : Ac.{0}} {s : ActionA C A} {t : ActionA D A} {u : ActionA E A}
    {i : AF C D} {o : AF D E} (a : s.ModData t i) (b : t.ModData u o) :
    s.ModData u (i.seq o) :=
  (a.promote.seq b.promote).toModData

namespace Key

variable (k : Key z) (T : Test ι)

abbrev posted := k.metal.post T.T.bar

def lowerPacket (p) : (k.posted T).action.ModData z.act
    ((acFunctor (T.atPacket _ p).h).seq (ink W).H0) :=
  StageRight.follow (k.metal.tight_vert T.T.bar (T.gen.obj p)).modData k.lower

end Key

structure Player (s : r.Start L m) (k : Key z) where
  showpiece : Performance (V).C A
  compare : Follows (k.posted U.test) (G).look.rep showpiece.action

namespace Player
variable {s : r.Start L m} {k : Key z} (P : Player s k)

abbrev act := P.showpiece.action

def mod (p) : P.act.ModData z.act ((G).Γ p) := by
  have d := StageRight.follow P.compare (k.lowerPacket U.test p)
  exact d

end Player

def Rig.Start.frame (s : r.Start L m) (x p h) :
    IsoA ((G).Γ p (X x)) (W.F (r.wire x p h)) :=
  (s.snap _ _ h).trans (r.rim x p h)

namespace Player
variable {s : r.Start L m} {k : Key z} (P : Player s k)

def grow (x p h a) :
    IsoA ((G).Γ p (P.act (X x) a)) (W.F (r.wire x p h ⊗ₒ a)) :=
  ((P.mod p).move _ _).symm.trans <|
    ((z.act.right a).iso (s.frame x p h)).trans (z.zip.move _ _)

def Sees (x) {a b} (f : W.arr a b) (u : Mor (P.act (X x) a) (P.act (X x) b)) : Prop :=
  ∀ p h, ((G).Γ p).map u ≫ₐ (P.grow x p h b).hom =
    (P.grow x p h a).hom ≫ₐ W.A.wl _ f

end Player
end OAI.NumberTheory.Langlands.LatticeModifications.StageRight
