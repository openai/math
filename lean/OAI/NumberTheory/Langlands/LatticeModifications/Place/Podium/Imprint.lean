module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Voucher
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Lyre
import OAI.NumberTheory.Langlands.Low.Door.Basic

/-!
# Year stamps and imprints
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac
open Low Supply
variable [Wires.ExtensionKit.{0,0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
variable {d : Podium B} {g : Foundry B S} {w : ℝ}


namespace Podium

/-- Tuning for a year. -/
abbrev Tuned (d : Podium B) (g : Foundry B S) := Calibrates d.cast g

lemma rank (d : Podium B) (X : B.N) : len _ (win 1 (d.cast X)) = d.A.W.rank (d.emb X) :=
  d.R.door.rank_eq (d.emb X)

lemma tuned (h : d.Aligned g.rank) (r : g.Ready) : d.Tuned g :=
  fun u => (rank d (g.ribbon.v u).unop).trans ((h (g.ribbon.v u)).trans (r.calibration u))

/-- Coupon pad operation on passive cuts. -/
def pad (d : Podium B) {X : B.N} (Y : B.N) (x : Sb (win w (d.cast X))) :
    Sb (win w (d.cast (X ⊗ₒ Y))) :=
  ((win w).map (d.cast.mul X Y).hom).push (x.tensor (⊤ : Sb (win w (d.cast Y))))

variable [QLinear B.N] (d) (b : d.R.Back) (t : d.Tuned g) (hw : 0 < w)

/-- Stamp at positive width for any word. -/
abbrev stamp (u : Sigils) :
    Epic.Stamp (d.gear b hw) (d.wire (g.lib.v u)) (d.cast (B.wire S u)) :=
  lyre t (d.echo b hw) u

lemma stamp_factor (u : Sigils) :
    (d.stamp b t hw u).factor = (B.fuel S).ribbon u :=
  lyre_factor t (d.echo b hw) u

lemma stamp_shifts (u : Sigils) : (d.stamp b t hw u).Shifts :=
  lyre_shifts t (d.echo b hw) u


lemma stamp_weaves [GenericKit.{0}] (r : g.Ready) {u v z : Sigils} (h : CatWords u v z) :
    (d.stamp b t hw u).Weaves (d.stamp b t hw v) (d.stamp b t hw z)
      (mergedCut d.cast h) ((g.lib.map d.wire).mul u v z) :=
  lyre_weaves t (d.echo b hw) r h

lemma tune_sp (X Y : B.N) (p : 0 < len _ (win 1 (d.cast Y)))
    (x : Sb (win w (d.cast X))) :
    (tune (d.echo b hw) X Y p).sp x = (d.pad Y x).op := by
  change (((win w).map ((d.cast.mul X Y).hom ≫ₐ ((d.echo b hw).app _).inv)).push
    (x.tensor (⊤ : Sb (win w (d.cast Y))))).op = _
  rw [AF.map_seq]
  erw [echo_inv, Mor.seq_aid]
  rfl

/-- Stamp is the dual of pad by the ribbon. -/
lemma sp_eq (u : Sigils) (x : Sb (win w (d.cast (B.wire S u)))) :
    (d.stamp b t hw u).sp x = (d.pad (g.ribbon.v u).unop x).op :=
  d.tune_sp b hw _ _ _ _

/-- Voucher at an arbitrary neutral wire and width (without calibration). -/
def voucher (X : B.N) :
    Epic.Stamp (d.gear b hw) (d.wire ((X ⊗ₒ tUnit _).op)) (d.cast X) :=
  (tune (d.echo b hw) X (tUnit _) (show 0 < Low.rank d.cast _ from
    (Low.rank_unit d.cast).symm ▸ zero_lt_one)).stamp

lemma voucher_shifts (X : B.N) : (d.voucher b hw X).Shifts :=
  (tune (d.echo b hw) X (tUnit _) _).shifts

lemma voucher_factor (X : B.N) : (d.voucher b hw X).factor = 1 :=
  Low.rank_unit d.cast

end Podium
end OAI.NumberTheory.Langlands.LatticeModifications.Place
