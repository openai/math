module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Overcast

/-!
# Also turn the spectator

Slots have a witness wire on the left. Dualizing the
whole carrier is compatible with using the dual witness.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands
open scoped Ac

namespace Porthole

variable {K C D : Ac.{0}} [Tensor K] [Abel C] [Measured C] [Abel D] [Measured D]
variable {F : AF K C} {G : AF K.op D}
variable (p : Porthole F) (q : Porthole G) (H : K) {s : ℝ}

theorem wall_rk (hp : p.rank H = s) (hs : 0 < s) {X}
    (x : (p.wall H hp hs).sys.pred X) :
    rk x = rk (α:=p.sys.pred (H ⊗ₒ X)) x / s :=
  div_mul_eq_div_div ((len C).sb x) p.W s

theorem wall_op_rk (hp : p.rank H = s) (hs : 0 < s) {X}
    (x : (p.wall H hp hs).sys.op.pred X) :
    rk x = rk (α:=p.sys.op.pred (H.op ⊗ₒ X)) x / s := by
  change rk (⊤ : (p.wall H hp hs).sys.pred X.unop) -
    rk (α:=(p.wall H hp hs).sys.pred X.unop) x =
    (p.sys.mass (H ⊗ₒ X.unop) - rk (α:=p.sys.pred (H ⊗ₒ X.unop)) x) / s
  rw [wall_rk, wall_rk _ _ _ _ x, ← sub_div]
  rfl

def reflect (hp : p.rank H = s) (hq : q.rank H.op = s) (hs : 0 < s)
    (e : p.sys.op.Emb q.sys) :
    (p.wall H hp hs).sys.op.Emb (q.wall H.op hq hs).sys where
  app {X} x := e.app (X := H.op ⊗ₒ X) x
  app_top := e.app_top
  app_bot := e.app_bot
  app_sup _ _ := e.app_sup _ _
  app_inf _ _ := e.app_inf _ _
  app_map f x := e.app_map (H.op ◁ₐ f) x
  app_pre f x := e.app_pre (H.op ◁ₐ f) x
  app_cyl Y X x := by
    change _ = q.sys.map (tAssoc H.op X Y).hom (q.sys.ten.cyl Y _)
    erw [← e.app_cyl, ← e.app_map]
    exact congrArg (fun x => e.app (X := H.op ⊗ₒ (X ⊗ₒ Y)) x)
      (p.sys.toPP.map_hom (tAssoc H X.unop Y.unop) _)
  rk_app {X} x := (wall_rk q H.op hq hs (X := X) _).trans
    ((congrArg (· / s) (e.rk_app (X := H.op ⊗ₒ X) x)).trans (wall_op_rk p H hp hs x).symm)

end Porthole


namespace Cloud

variable (A : Cloud) [A.Central] [Abel A.C.op] [Wires.ExtensionKit.{0,0}]
  [QLinear A.op.C] (w : {x : ℝ // 0 < x})

def portTurnback :
    (A.R.port w.property).sys.op.Emb (A.op.armorPullback w).sys :=
  ((A.op.armorCompare w).symm (A.op.armorCompare_surjective w)).comp (A.turnRaw w)

theorem rank_turnback (X : A.N) :
    (A.op.armorPullback w).rank X.op = A.W.rank X := by
  erw [← Porthole.mass_eq, ← (A.portTurnback w).mass_eq, WireSys.mass_op,
    Porthole.mass_eq, A.R.port_rank]

end Cloud

namespace ArithmeticShtukas.Display

variable [Serre.Available.{0}] [Brew] [Blend] [Wires.ExtensionKit.{0,0}]
variable {I L : Type} {B : Cloud} [B.Central]
variable {D : DiskChart} {V : UFrame L} {U : UFrame I}
variable {S : Slots B D V} {a : Band D}
variable {K : I → (V.brew fun _ => B).N}
local notation "Low" => U.brew fun _ => B
local notation "Sea" => V.brew fun _ => B
local notation "T" => U.brew fun _ => Sea
variable (s : Shot S a U K)
variable [Abel (U.brew fun _ => V.brew fun _ => B).C.op]
  [QLinear (U.brew fun _ => V.brew fun _ => B).op.C]
variable (w : {x : ℝ // 0 < x})

/-- Negative port after slot, on the original wires of the brew. -/
@[instance_reducible]
def Shot.bank :=
  (((T).op.armorPullback w).wall s.wire.op (((T).rank_turnback w _).trans s.rank)
    s.pos).pull (U.tint B V).F.op

def Shot.flip : (Rig.slotPort s w.property).sys.op.Emb (s.bank w).sys :=
  ((Porthole.reflect ((T).R.port w.property) _ s.wire
    (((T).R.port_rank _ _).trans s.rank)
    (((T).rank_turnback w _).trans s.rank) s.pos
    ((T).portTurnback w)).pull _).comp (WireSys.pullOp
    (((T).R.port w.property).wall s.wire (((T).R.port_rank _ _).trans s.rank) s.pos).sys (U.tint B V).F)

lemma Shot.bank_W : (s.bank w).W = s.scale := by
  change ((T).op.armorPullback w).W * s.scale = _
  rw [show ((T).op.armorPullback w).W = 1 from ?_, one_mul]
  exact (T).op.armor.w w

end ArithmeticShtukas.Display
end OAI.NumberTheory.Langlands
