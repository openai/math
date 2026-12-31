module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Rig
public import OAI.NumberTheory.Langlands.Wires.RunPort
public import OAI.NumberTheory.Langlands.TensorPP.Spectate

/-!
# Endpoint and slot specializations on rig ports

For a slot reading the target port includes the left spectator (padded slot);
its width is chosen to be exactly `d * s.scale`.

Normalized using ports **throughout**, including this file's local
conventions: `scale` is the factor for *unnormalized* lengths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac

namespace Porthole

universe u
variable {K C : Ac.{u}} [Tensor K] [Abel C] [Measured C]
variable {F : AF K C} (p : Porthole F)
variable (H : K) {s : ℝ}

/-- Put a spectator `H` on the left, setting its scale literally to `s`. -/
@[instance_reducible] def wall (he : p.rank H = s) (hs : 0 < s) :
    Porthole ((tLeft H).seq F) where
  ten := p.ten.spectate H
  W := p.W * s
  pos := mul_pos p.pos hs
  unit := by
    change len C (F (H ⊗ₒ tUnit K)) = _
    rw [p.len_val, p.rank_tensor, p.rank_unit, mul_one, he]
  sz {X} x Y := by
    change (len C).sb ((F.iso (tAssoc H X Y)).hom.push (p.cyl Y x)) =
      _ * (len C (F (H ⊗ₒ Y)) / _)
    rw [(len C).sb_push_monic (F.iso _).hom_monic, p.sz,
      p.len_val Y, mul_div_cancel_left₀ _ p.pos.ne',
      p.len_val, p.rank_tensor, he, ← mul_assoc,
      mul_div_cancel_left₀ _ (mul_pos p.pos hs).ne']

theorem wall_cyl (he : p.rank H = s) (hs : 0 < s) {X} (Y : K) (x) :
    (p.wall H he hs).cyl Y (X := X) x =
      (F.map (tAssoc H X Y).hom).push (p.cyl Y x) := rfl

end Porthole

namespace ArithmeticShtukas.Display.Rig
open Cloud Wires

variable [Serre.Available.{0}] [Brew] [Blend]
variable {I L : Type} {B : Cloud} {D : DiskChart} {V : UFrame L}
variable {S : Slots B D V} {a : Band D} {U : UFrame I}
variable [ExtensionKit.{0,0}]
variable {d : ℝ}

local notation "Sea" => V.brew fun _ => B
local notation "Low" => U.brew fun _ => B
local notation "SlotsU" => U.brew fun _ => Sea

variable {K : I → (V.brew fun _ => B).N}

@[instance_reducible] def slotPort (s : Shot S a U K) (hd : 0 < d) :
    Porthole (s.F.seq ((SlotsU).W.eval d)) :=
  (((SlotsU).R.port hd).wall s.wire
    (((SlotsU).R.port_rank _ _).trans s.rank)
    s.pos).pull (U.tint B V).F

theorem slotPort_cyl (s : Shot S a U K) (hd : 0 < d) {X} (Y) (x) :
    (slotPort s hd).cyl Y (X := X) x =
      (((SlotsU).W.eval d).map (tAssoc s.wire
        ((U.tint B V).F X) ((U.tint B V).F Y)).hom).push
        ((SlotsU).R.cyl ((U.tint B V).F Y) x) := by
  rw [slotPort, Porthole.pull_cyl, Porthole.wall_cyl]
  have : ((U.tint B V).F.mul X Y).hom = aid _ := rfl
  rw [this, AF.map_aid]
  exact Mor.aid_push _

variable [B.Central] {P : Pod B D} (R : Rig S a U)

/-- Endpoint specialization. -/
def epSpec (h : R.Holds P) (hd : 0 < d) (z : a.Ends I) :
    (R.actor.R.port hd).Spec ((Low).R.port hd) where
  sp := (R.ep z).sp
  sp_bot := (R.ep z).sp_bot _ _
  sp_top := (R.ep z).sp_top _ _
  inc f _ _ hi := (R.ep z).inc f hi
  rk_sp p := by
    change (len _).sb ((R.ep z).sp p) / d = (len _).sb p / d
    rw [(R.ep z).len_sp, h.ep_scale, one_mul]
  sp_cyl Y _ p := by
    refine (h.ep_whisk z Y p).trans ?_
    change (((Low).W.eval d).map (aid _)).push _ = _
    rw [AF.map_aid]
    exact Mor.aid_push _

theorem epSpec_sb (h : R.Holds P) (hd : 0 < d) (z : a.Ends I) {X}
    (p : Sb (R.actor.W.eval d X)) :
    (R.epSpec h hd z).sb p = (R.ep z).sp p := rfl

/-- Slot specialization. -/
def slotSpec (h : R.Holds P) (hd : 0 < d) (s : Shot S a U K) :
    (R.actor.R.port hd).Spec (slotPort s hd) where
  sp := (R.slot s).sp
  sp_bot := (R.slot s).sp_bot _ _
  sp_top := (R.slot s).sp_top _ _
  inc f _ _ hi := (R.slot s).inc f hi
  rk_sp p := by
    change (len _).sb ((R.slot s).sp p) / (d * s.scale) = (len _).sb p / d
    rw [(R.slot s).len_sp, h.slot_scale, mul_comm d,
      mul_div_mul_left _ _ s.pos.ne']
  sp_cyl Y _ p := (h.slot_whisk s Y p).trans (slotPort_cyl _ _ _ _).symm

theorem slotSpec_sb (h : R.Holds P) (hd : 0 < d) (s : Shot S a U K) {X}
    (p : Sb (R.actor.W.eval d X)) :
    (R.slotSpec h hd s).sb p = (R.slot s).sp p := rfl

end ArithmeticShtukas.Display.Rig
end OAI.NumberTheory.Langlands
