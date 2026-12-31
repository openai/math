module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.PlaceActual
public import OAI.NumberTheory.Langlands.Low.Door.GenOn
public import OAI.NumberTheory.Langlands.WireSys.Pull

/-!
# Door issuer wires over the Podium
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac

section

variable {K L M : Ac.{0}} [Tensor K] [Tensor L] [Tensor M]
variable (W : WireSys M) (F : TFun K L) (G : TFun L M)

lemma joint_cyl (X Y : K) (p : W.pred (G (F X))) :
    ((W.pull G).pull F).ten.cyl Y p = (W.pull (F.seq G)).ten.cyl Y p := by
  change W.map (G.map (F.mul X Y).hom) (W.map (G.mul _ _).hom _) =
    W.map ((G.mul _ _).hom ≫ₐ G.map (F.mul X Y).hom) _
  exact (W.map_seq ..).symm

def joint : ((W.pull G).pull F).Emb (W.pull (F.seq G)) where
  toHom := .id _
  rk_app _ := rfl
  app_cyl Y X p := joint_cyl W F G X Y p

end

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} {p : Nat.Primes}
open Low

namespace Podium

variable (d : Podium B)

/-- Ambient issuer cuts; on the Actual model this is Outpost.sys. -/
abbrev ambient := (d.cast.seq (genT d.R.C)).wireSys

abbrev through := (genPort d.R.F).sys.pull d.emb

def fromBright :
    (bright (FG d.R.C)).sys.Emb (WireSys.ofCategory (FG d.R.C)) where
  toHom := .id _
  app_cyl _ _ _ := rfl
  rk_app _ := (div_one _).symm


def fromThrough : d.through.Emb d.ambient :=
  let a := (((fromBright d).pull (genT d.R.C)).pull d.R.F).pull d.emb
  let W := WireSys.ofCategory (FG d.R.C)
  (joint W d.cast (genT d.R.C)).comp
    ((joint (W.pull (genT d.R.C)) d.emb d.R.F).comp a)

def toThrough : d.ambient.Emb d.through where
  toHom := .id _
  rk_app {X} p := (d.fromThrough.rk_app (X := X) p).symm
  app_cyl Y {X} p := (d.fromThrough.app_cyl Y (X := X) p).symm

/-- The issuer subsystem. -/
abbrev w := d.R.door.genSub.sys.pull d.emb

def openW : d.w.Emb d.ambient :=
  d.fromThrough.comp (d.R.door.genSub.incl.pull d.emb)

lemma openW_apply {X} (p : d.w.pred X) : d.openW p = p.val := rfl

end Podium
end OAI.NumberTheory.Langlands.LatticeModifications.Place
