module

public import OAI.NumberTheory.Langlands.Stock.Pad
public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Redemption
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Cell amplification into an exposure target

Spectate, contract, pull back. Compatibility on old plain cuts supported
away from the pad, and with relocation.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pins
open scoped Ac
open WireSys Amplifier
attribute [local instance_reducible] PackOn.after

variable {A B : Ac.{0}} [Tensor A] [Tensor B] [Abel B] [Measured B] [TensorMeasured B]
    {S T : Store.{0}} {D : ChartBook S} {K : PackOn D A} {Q : Stock B T}
    [Reamp.{0}] {j : TFun A B}
    (H : (ofCategory B).Amplifier (K.after j) Q.sys)
    {d : T.Region} {R : B}
    (h : (ofCategory B).mass R = 1) (p : Q.Pad d R)


@[expose] public def gift :
    (cell (ofCategory B) j h).Amplifier K (Q.sys.pull j) :=
  ((H.spectate h).post (p.contract (H.mass h))).upstream

omit [Reamp.{0}] [Abel B] [Measured B] [TensorMeasured B] in
private theorem turn_nat {Y Z : B} (g : Mor Y Z) (E X : B) :
    E ◁ₐ (g ▷ₐ X) ≫ₐ (turn ..).hom = (turn ..).hom ≫ₐ g ▷ₐ (E ⊗ₒ X) := by
  have hh (Y) : (turn E Y X).hom =
      (tAssoc ..).inv ≫ₐ (tBraid ..).hom ▷ₐ X ≫ₐ (tAssoc ..).hom := rfl
  rw [hh,hh,← Mor.seq_assoc,tAssoc_inv_nat,Mor.seq_assoc,
    ← Mor.seq_assoc (_ ▷ₐ X), ← wr_seq, tBraid_nat, wr_seq, Mor.seq_assoc (_ ▷ₐ X),
    tAssoc_nat,tMap_aid,Mor.seq_assoc,Mor.seq_assoc]

private theorem spectate_move {m n} (e : Matches H m n)
    {s t} (a : D.Sends m s t) {X}
    (u : ((ofCategory B).spectate R h).pred (j (K.bat s) ⊗ₒ X)) :
    (Q.ctrl.storage _).move n ((H.spectate h).close s u) =
    (H.spectate h).close t ((K.after j).relocate _ a u) := by
  rw [(H.spectate_spec h).close,(H.spectate_spec h).close,e a]
  congr 1
  change (ofCategory B).map _ _ =
    (ofCategory B).map _ ((ofCategory B).map (R ◁ₐ (_ ▷ₐ X)) _)
  rw [← PP.map_seq,← PP.map_seq,turn_nat]
  rfl

public theorem gift_move {m n} (e : Matches H m n) (c : T.Agree d n 1)
    {s t} (a : D.Sends m s t) {X}
    (u : (cell (ofCategory B) j h).pred (K.bat s ⊗ₒ X)) :
    (Q.ctrl.storage _).move n ((gift H h p).close s u) =
    (gift H h p).close t (K.relocate _ a u) := by
  rw [gift,upstream_close,upstream_close,post_close,post_close,
    relocate_up, ← spectate_move H h e a]
  exact p.move _ c _

public theorem gift_plain (t) {X Y} (f : Mor Y (K.bat t ⊗ₒ X))
    {q : Q.sys.pred (j X)}
    (a : H.close t ((ofCategory B).map (j.map f ≫ₐ (j.mul ..).inv) ⊤) = q)
    (s : Q.ctrl.Supports dᶜ q) :
    (gift H h p).close t ((cell (ofCategory B) j h).map f ⊤) = q := by
  let b := (ofCategory B).spectateEmb R h
  have hb : (cell (ofCategory B) j h).map f ⊤ =
      b ((ofCategory B).map (j.map f) ⊤) := by
    rw [b.app_map,b.app_top]; rfl
  rw [gift,upstream_close,post_close,hb,← b.app_map,
    ← PP.map_seq,(H.spectate_spec h).lift,a]
  exact p.apart _ s

public theorem gift_base {X} (u : (cell (ofCategory B) j h).pred X) :
    (gift H h p).base u = (p.rho (j X)).hom.push (H.base u) := by
  rw [gift,upstream_base,← (H.spectate_spec h).base]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Pins
