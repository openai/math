module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.ZephyrMark
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Capital

/-!
# Horizontal rank vouchers

Single-year comparisons on vanishing cuts. A feature of horizontal
rank is that vouchers interchange joins and meets exactly. In
particular, the span defect lower bound `floor_sum` becomes an
equality `rank_sum`. And if two opals have small debt (gap against
the plan, scaled by the ribbon), the cut for the join
is close to the intersection of the cuts, by `rank_joint`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Willet

open ArithmeticIntersections Arith Supply Solo KH
open scoped Ac

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [Reamp.{0}]
  {W : Palace S} (P : Pulp W)

variable (w : Sigils)

abbrev rankVoucher := voucher P.seat.tailor () W.foundry w

/-- At horizontal rank the voucher of the join is the meet of the vouchers. -/
theorem rankVoucher_sup (a b) : rankVoucher P w (a ⊔ b) =
    rankVoucher P w a ⊓ rankVoucher P w b := by
  have e : W.foundry.dye (W := P.seat.sys) w (a ⊔ b) =
      W.foundry.dye w a ⊓ W.foundry.dye w b :=
    P.seat.sys.op.ten.cyl_inf _ _ _
  exact (congrArg P.seat.dress.direct.base.app e).trans (P.seat.dress.direct.base.app_inf _ _)

theorem rankVoucher_inf (a b) : rankVoucher P w (a ⊓ b) =
    rankVoucher P w a ⊔ rankVoucher P w b := by
  have e : W.foundry.dye (W := P.seat.sys) w (a ⊓ b) =
      W.foundry.dye w a ⊔ W.foundry.dye w b :=
    P.seat.sys.op.ten.cyl_sup _ _ _
  exact (congrArg P.seat.dress.direct.base.app e).trans (P.seat.dress.direct.base.app_sup _ _)

section
variable {B : Backdrop} {g : Foundry B S} {X : WireSys B.N} {x : Tailor X} (v : x.a.View)
  {s : g.Shop} (c : Capital x s) {r : (B.script S X).Record} {A : Tokens}
  (hr : r.Sound) (h : A ⊆ r.tray.kit.tokens) (pl : A.Plain)
  (a b : B.Opals S X) (y : ℚ)

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [Reamp]

private theorem via {C : Ac.{0}} [Abel C] [Measured C] {D E : C} {f : Mor D E}
    (e : f.Epic) (u t : Sb E) :
    gap ⊤ (u ⊔ t) = gap ⊤ (f.pull u ⊔ f.pull t) := by
  rw [← e.pull_sup, ← f.gap_gc, ← f.pull_top, e.push_pull]

include c hr h pl

private theorem sumGap :
    gap ⊤ (high x v s a r y A ⊔ high x v s b r y A) =
    let w := word r A
    let V := voucher x v g w
    gap ⊤ (V (a.gem y w) ⊔ V (b.gem y w) ⊔ V (r.plan w)) := by
  rw [via (c.validate v hr h pl).1, c.high_pull v a hr h pl, c.high_pull v b hr h pl,
      sup_sup_sup_comm, sup_idem]

/-- Lower bound on span defect for billed cuts, using the gem-plan intersection. -/
theorem floor_sum :
    let w := word r A
    rk (a.gem y w ⊓ b.gem y w ⊓ r.plan w) * (B.fuel S).ribbon w ≤
    gap ⊤ (high x v s a r y A ⊔ high x v s b r y A) := by
  have anti : Antitone (voucher x v g (word r A)) := by
    intro p q le
    rw [← gap_nonpos]
    apply (c.voucher_gap_le ..).trans
    rw [gap_eq_zero.mpr le, zero_mul]
  rw [sumGap v c hr h pl]
  dsimp only
  rw [← c.voucher_fare v]
  exact gap_anti_right (sup_le (sup_le
    (anti (inf_le_left.trans inf_le_left))
    (anti (inf_le_left.trans inf_le_right))) (anti inf_le_right)) _

end

variable (c : Capital P.seat.tailor W.shop) {r : P.seat.script.Record} {A : Tokens}
  (hr : r.Sound) (h : A ⊆ r.tray.kit.tokens) (pl : A.Plain)
  (a b : P.seat.Opals) (y : ℚ)

abbrev seatCut (r : P.seat.script.Record) (A : Tokens) :=
  high P.seat.tailor () W.shop a r y A

include c hr h pl

theorem rank_sum :
    let w := word r A
    gap ⊤ (seatCut P a y r A ⊔ seatCut P b y r A) =
    rk (a.gem y w ⊓ b.gem y w ⊓ r.plan w) * (W.bg.fuel S).ribbon w := by
  dsimp only [seatCut]
  rw [sumGap () c hr h pl]
  dsimp only
  erw [← rankVoucher_inf, ← rankVoucher_inf]
  exact c.voucher_fare ..

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [Reamp] c hr h pl in
private theorem joint {C : Ac.{0}} [Abel C] [Measured C] {D E : C} {f : Mor D E}
    (e : f.Epic) (u t : Sb D) (a b : Sb E) :
    rdist (a ⊓ b) (f.push (u ⊓ t)) ≤
    rdist (f.pull a) u + rdist (f.pull b) t := by
  calc
    _ = rdist (f.push (f.pull a ⊓ f.pull b)) (f.push (u ⊓ t)) := by rw [← f.pull_inf, e.push_pull]
    _ ≤ rdist (f.pull a ⊓ f.pull b) (u ⊓ t) := add_le_add (f.gap_push ..) (f.gap_push ..)
    _ ≤ _ := le_trans (le_add_of_nonneg_left (rdist_nonneg ..)) (rdist_sup_add_rdist_inf ..)

private theorem debt :
    rdist ((changeBill P.seat.tailor () W.shop r A).pull (seatCut P a y r A))
      (rankVoucher P _ (a.gem y (word r A))) ≤
    gap (a y (word r A)) (r.plan _) * (W.bg.fuel S).ribbon (word r A) := by
  have le : a.gem y (word r A) ≤ a y (word r A) :=
    by unfold Backdrop.Opals.gem; split; exact bot_le; exact le_rfl
  exact (c.high_debt _ a hr h pl y).trans
    (mul_le_mul_of_nonneg_right (gap_mono_left le _) ((W.bg.fuel S).ribbon_pos _).le)

theorem rank_joint :
    rdist (seatCut P a y r A ⊓ seatCut P b y r A) (seatCut P (a ⊔ b) y r A) ≤
    let w := word r A
    gap (a y w) (r.plan w) * (W.bg.fuel S).ribbon w +
    gap (b y w) (r.plan w) * (W.bg.fuel S).ribbon w := by
  have e : (a ⊔ b).gem y (word r A) = a.gem y (word r A) ⊔ b.gem y (word r A) := by
    unfold Backdrop.Opals.gem
    split
    · rw [sup_idem]
    · rfl
  unfold seatCut
  erw [c.high_formula _ (a ⊔ b) hr h pl, e, ← rankVoucher, rankVoucher_sup]
  exact (joint (c.validate _ hr h pl).1 ..).trans
    (add_le_add (debt P c hr h pl a y) (debt P c hr h pl b y))

theorem seatCut_bot : seatCut P ⊥ y r A = ⊤ := by
  have e : (⊥ : P.seat.Opals).gem y (word r A) = ⊥ := by unfold Backdrop.Opals.gem; split <;> rfl
  erw [seatCut, c.high_formula _ _ hr h pl, e, Capital.voucher_bot]
  simpa only [Mor.pull_top] using (c.validate () hr h pl).1.push_pull ⊤

end OAI.NumberTheory.Langlands.LatticeModifications.Willet
