module
public import OAI.NumberTheory.Langlands.LatticeModifications.StageRight.Player
public import OAI.NumberTheory.Langlands.LatticeModifications.StageRight.Spark
public import OAI.NumberTheory.Langlands.LatticeModifications.Encore.Note
public import OAI.NumberTheory.Langlands.LatticeModifications.Encore.Tremolo
public import OAI.NumberTheory.Langlands.LatticeModifications.Encore.Coherent
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Revel
public import OAI.NumberTheory.Langlands.Active.Rote
public import OAI.NumberTheory.Langlands.Law.Join
public import OAI.NumberTheory.Langlands.Calibration.Defs

/-! # Credentials for an act -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.StageRight
open DG _root_.CategoryTheory Windrow
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable [Db.Law]
    {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
    {S : Store} {W : Stock A S}
    {ι : Type} {U : Studio ι} {J : Graph} {j : J.Map U.seed}
    {L : Lab ι} {m : Seal.Mode}
variable {r : Rig W j} {z : W.A.Zoom (len A)}

local notation "G" => r.gauge L m
local notation "V" => Scene.sec (U.stage L) m
local notation "g" => Scene.gen (U.stage L) m
local notation "X" => fun x => Graph.Rep.obj g (j.obj x)

namespace Player

variable {s : r.Start L m} {k : Key z} (P : Player s k)

structure Anchors : Prop where
  static (x) {a b} (f : W.arr a b) : W.stored.Supports r.bank f → ∃ u, P.Sees x f u
  seat {x a y} (w : r.Mark x a y) : ∃ i : IsoA (P.act (X x) a) (X y), ∀ p h l,
    ((G).Γ p).map i.hom ≫ₐ (s.frame y p l).hom =
      (P.grow x p h a).hom ≫ₐ W.F.map (w.step p h l).hom
  detect {x y a b} (f g' : Mor (P.act ((g).obj x) a) (P.act ((g).obj y) b)) :
    (∀ᶠ p in U.test.high, ((G).Γ p).map f = ((G).Γ p).map g') → f = g'
  through {p q} (v : p ⟶ q) (o a) :
    ((P.mod p).move o a).hom ≫ₐ ((G).beam v).app _ =
      z.act.map (((G).beam v).app o) (aid a) ≫ₐ ((P.mod q).move o a).hom

structure Tuned {a b} (e : Spark W r.bank a b)
    (u : S.Region → Encore.Tie P.showpiece a b) :
    Prop extends Encore.Tremolo P.showpiece a b S.tails u where
  seed (x) : ∀ᶠ t in S.tails, P.Sees x (e.arc t).hom (u t (X x)).hom
  acted (x c) : ∀ᶠ t in S.tails, ∀ p h,
    Encore.Note (P.mod p) z.zip W.A (P.grow x p h c).hom (e.arc t).hom (u t _).hom
  live {x p} (_ : U.roll.live (j.obj x) p) {y c}
      (_ : IsoA y (P.act (X x) c)) {w} (i : IsoA ((G).Γ p y) (W.F w)) :
    ∀ᶠ t in S.tails,
      Encore.Note (P.mod p) z.zip W.A i.hom (e.arc t).hom (u t _).hom

structure Act : Prop extends P.Anchors where
  discrete (x a y b) : (V).C.NoNeg (P.act ((g).obj x) a) (P.act ((g).obj y) b)
  attested : Attested _ _ P.showpiece P.compare
  enhanced : Encore.Coherent P.showpiece
  smaller {B : Ac.{0}} [Tensor B] (v : TFun B A) : Encore.Coherent (P.showpiece.restrict v)
  revel : (V).Revel (len A) P.showpiece
  play {a b} (e : Spark W r.bank a b) : ∃ u, P.Tuned e u
  lit {B : Ac.{0}} [Tensor B] [Abel B] [Measured B] [TensorMeasured B] [AllLengths B]
    (join : Law.JoinPrinciple B) (v : TFun B A) (w : ∀ x, len A (v x) = len B x)
    (rote : W.A.Rote v) :
      Calibration.Regular (P.act.restrict v) ∧
        ∀ u ∈ L.tube, Calibration.Lit (P.act.restrict v) ((V).P.price u)

end Player
end OAI.NumberTheory.Langlands.LatticeModifications.StageRight
