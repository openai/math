module

public import OAI.NumberTheory.Langlands.LatticeModifications.Outskirt.Unpack
public import OAI.NumberTheory.Langlands.LatticeModifications.Jump
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Capital
import OAI.NumberTheory.Langlands.Porthole.TagMetric

/-! Recover a raw equation at the seat. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Outskirt

open ArithmeticIntersections Arith Supply Solo KH
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  [Reamp.{0}] {W : Palace S}

variable (a : Seat W)

abbrev DressCut (w : Sigils) :=
  Sb ((a.tailor.a.eye ()).eval (a.tailor.wire (W.foundry.coin w)))

abbrev Raw (w : Sigils) := W.bg.Cuts S a.sys w

def fetch (two : Two a.sys) (w : Sigils) (c : DressCut a w) : Raw a w :=
  (unpack a.dress.direct a.dress.direct_full two (X := (W.bg.lib S).v w)
    (Y := W.foundry.ribbon.v w) c).choose

/-- Currency error: raw equation doesn't fit a dressed claim. -/
abbrev error (w : Sigils) (c : DressCut a w) (p : Raw a w) :=
  rdist c (voucher a.tailor () W.foundry w p)

private theorem wire_dist {w : Sigils} (u v : DressCut a w) :
    rdist u v = dist ((a.tailor.port ()).tag u) ((a.tailor.port ()).tag v) := by
  rw [Porthole.dist_tag, show (a.tailor.port ()).W = 1 from a.tailor.a.w (), div_one]
  rfl

private theorem cost (cap : Capital a.tailor W.shop)
    (w) (p q : Raw a w) :
    rdist p q * (W.bg.fuel S).ribbon w =
      rdist (voucher a.tailor () W.foundry w p) (voucher a.tailor () W.foundry w q) := by
  rw [rdist_comm p, rdist, add_mul, ← cap.dye_gap, ← cap.dye_gap, wire_dist]
  exact (a.dress.direct.base.dist_app (W.foundry.dye _ p) (W.foundry.dye _ q)).symm

variable [VelocityKit.{0}] (P : Pulp W) (y : P.Suit)

def extend (w) (c : DressCut P.seat w) : DressCut (P.mirror y).seat w :=
  P.glare y c

theorem error_extend (w) (c) (p : Raw P.seat w) :
    error (P.mirror y).seat w (extend P y w c) (P.turn p) = error P.seat w c p := by
  have dye : P.turn.op (W.foundry.dye w p) = W.foundry.dye w (P.turn p) :=
    WireSys.Emb.app_cyl ..
  unfold error
  rw [wire_dist, wire_dist]
  change dist (P.glare y c) (y.direct.base (W.foundry.dye w (P.turn p))) = _
  erw [← dye, ← P.glare_base, WireSys.Emb.dist_app]
  rfl

theorem refund (cap : Capital (P.mirror y).seat.tailor W.shop)
    (two : Two P.seat.sys) (w : Sigils) (c : DressCut P.seat w) (q : Raw (P.mirror y).seat w) :
    let p := fetch P.seat two w c
    let δ := error (P.mirror y).seat w (extend P y w c) q
    rdist (P.turn p) q * (W.bg.fuel S).ribbon w ≤ 3 * δ := by
  intro p δ
  have e : error P.seat w c p ≤ 2 * δ := by
    unfold δ error
    rw [wire_dist, wire_dist]
    exact (unpack P.seat.dress.direct P.seat.dress.direct_full two (X := (W.bg.lib S).v w)
      (Y := W.foundry.ribbon.v w) c).choose_spec P.turn y.direct (P.glare y)
        (fun i => P.glare_close i) q
  rw [cost _ cap]
  apply (rdist_triangle _ (extend P y w c) _).trans
  rw [rdist_comm, show (3 : ℝ) = 2 + 1 by norm_num, add_mul, one_mul]
  exact add_le_add ((error_extend P y w c p).le.trans e) le_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Outskirt
