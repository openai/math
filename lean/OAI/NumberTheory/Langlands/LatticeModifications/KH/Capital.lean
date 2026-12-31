module

public import OAI.NumberTheory.Langlands.LatticeModifications.OpalTreasury
public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Candel
public import OAI.NumberTheory.Langlands.LatticeModifications.Written
import OAI.NumberTheory.Langlands.Porthole.TagMetric
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.WireSys.OpBasic
import OAI.NumberTheory.Langlands.Obs.Metric

/-!
# Single-year capital

At a tailor with an official shop, a peg pays by the specialization
of the dye in the Armor. Compare high plate deficiencies through
the bill. Used to transfer both horizontal price and inclusion data.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Supply PIT Emission
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {g : Foundry B S} {W : WireSys B.N}

/-- Working hypotheses on a tailor and a shop. -/
structure Capital (x : Tailor W) (s : g.Shop) : Prop where
  ready : g.Ready
  official : s.Official
  conductive : x.Conductive
  staffed : (x.actor s).Staffed
  written r : r.Sound → Written r.tray (s.chart x r).book ((x.actor s).gear r)

variable (x : Tailor W) (v : x.a.View)

/-- Voucher: charge the currency through specialization in the armor. -/
def voucher (g : Foundry B S) (w : Sigils) (p : B.Cuts S W w) :
    Sb ((x.a.eye v).eval (x.wire (g.coin w))) :=
  (x.special v).sp (g.dye w p)

namespace Capital
variable {x} {s : g.Shop} (z : Capital x s)
include z

theorem key : x.Key s := z.official.key z.conductive z.staffed

theorem mass : W.op.mass = g.rank := Backdrop.Opals.annual_mass z.staffed


theorem dye_gap (w) (p q : B.Cuts S W w) :
    gap (g.dye w p) (g.dye w q) = gap q p * (B.fuel S).ribbon w := by
  erw [Foundry.dye, Foundry.dye, W.op.gap_cyl, W.gap_toOp, z.mass, z.ready.calibration]
  rfl

omit z in
private theorem gap_voucher (w) (p q : B.Cuts S W w) :
    gap (voucher x v g w p) (voucher x v g w q) =
      gap ((x.special v).sp (g.dye w p)) ((x.special v).sp (g.dye w q)) := by
  have e := (x.port v).gap_tag (voucher x v g w p) (voucher x v g w q)
  rw [show (x.port v).W = 1 from x.a.w v, div_one] at e
  exact e.symm

theorem voucher_gap_le (w) (p q : B.Cuts S W w) :
    gap (voucher x v g w p) (voucher x v g w q) ≤
      gap q p * (B.fuel S).ribbon w := by
  rw [gap_voucher, ← z.dye_gap]
  exact ((x.special v).obs.gap_sp_le _ _).trans_eq (one_mul _)


omit z in
private theorem dyed_bot (w : Sigils) : g.dye w (⊥ : B.Cuts S W w) = ⊤ :=
  W.op.ten.cyl_top _

omit z in
theorem voucher_bot (w) : voucher x v g w ⊥ = ⊤ := by
  rw [voucher, dyed_bot, (x.special v).sp_top]

theorem voucher_fare (w) (p : B.Cuts S W w) :
    gap ⊤ (voucher x v g w p) = rk p * (B.fuel S).ribbon w := by
  have hp : rk p = gap p ⊥ := by simp [gap]
  rw [← voucher_bot, gap_voucher, hp, ← z.dye_gap, dyed_bot]
  rw [gap, gap, (x.special v).rk_sp, (x.special v).sp_top, top_inf_eq,
      top_inf_eq, (x.special v).rk_sp]


end Capital

abbrev word (r : (B.script S W).Record) (A : Tokens) := r.tray.currencyWord A

abbrev changeBill (s : g.Shop) (r : (B.script S W).Record) (A : Tokens) :
    Mor ((x.a.eye v).eval (x.wire (g.coin (word r A))))
      ((x.a.eye v).eval (((x.actor s).gear r).v (deg A))) :=
  (x.a.eye v).eval.map ((x.actor s).bill r A)

abbrev awardTorch (s : g.Shop) (o : B.Opals S W) :=
  (o.treasury s x).torch v

abbrev high (s : g.Shop) (o : B.Opals S W) (r : (B.script S W).Record) (c : ℚ) (A : Tokens) :
    Sb ((x.a.eye v).eval (((x.actor s).gear r).v (deg A))) :=
  (awardTorch x v s o).cut r c false A

namespace Capital

variable {x} {s : g.Shop} (z : Capital x s)
  {r : (B.script S W).Record} {A : Tokens}

private theorem attest {C D : Ac.{0}} [Abel D] (T : AF C D)
    {X Y Z : C} (f : Mor X Y) (split : ∃ l, l ≫ₐ f = aid _)
    (e : Y = Z) :
    (T.map (castArrow rfl e f)).Epic ∧ (T.map (castArrow rfl e f)).ker = (T.map f).ker := by
  cases e
  obtain ⟨l,hl⟩ := split
  have h : T.map l ≫ₐ T.map f = aid _ := by rw [← T.map_seq, hl, T.map_aid]
  have epic : (T.map l ≫ₐ T.map f).Epic := by rw [h,Mor.epic_iff_range]; simp
  exact ⟨epic.of_seq,rfl⟩

include z

theorem validate (hr : r.Sound) (h : A ⊆ r.tray.kit.tokens) (pl : A.Plain) :
    (changeBill x v s r A).Epic ∧
    (changeBill x v s r A).ker = voucher x v g _ (r.plan (word r A)) := by
  have e : ((x.actor s).chart r).book.v (r.tray.base A) = ((x.actor s).gear r).v (deg A) :=
    (congrArg _ (pl.base _)).trans ((z.written _ hr).page h pl).symm
  have sub := hr.names.base_sub h
  have split := (z.key.shiny.valid _ hr).quotient.split sub
  unfold changeBill Costume.bill Dust.Chart.bill
  erw [dite_eq_left e]
  obtain ⟨epic,ker⟩ := attest (x.a.eye v).eval (((x.actor s).chart r).π _) ⟨_,split⟩ e
  exact ⟨epic,ker.trans (z.key.ker v r _ hr sub)⟩


variable (o : B.Opals S W)
theorem award (c : ℚ) :
    ((x.a.eye v).eval.map ((o.treasury s x).award r c A)).range =
      (changeBill x v s r A).push (voucher x v g _ (o.gem c (word r A))) := by
  have coat : ((x.a.eye v).eval.map (o.peg g x c (word r A))).range = _ :=
    o.peg_range z.official z.conductive z.staffed c (word r A) v
  rw [Costume.Treasury.award, AF.map_seq, Mor.range_seq]
  exact congrArg (changeBill x v s r A).push coat


variable (hr : r.Sound) (h : A ⊆ r.tray.kit.tokens) (pl : A.Plain)
include hr h pl

theorem high_formula (c : ℚ) :
    high x v s o r c A = (changeBill x v s r A).push (voucher x v g _ (o.gem c (word r A))) := by
  by_cases e : c = 0
  · subst c
    rw [o.gem_zero, voucher_bot, Mor.push_top,
        Mor.epic_iff_range.mp (z.validate v hr h pl).1]
    rfl
  change (if c = 0 then ⊤ else _) = _
  rw [ite_eq_right e]
  exact z.award v o c

theorem high_award (c : ℚ) :
    high x v s o r c A =
      ((x.a.eye v).eval.map ((o.treasury s x).award r c A)).range :=
  (z.high_formula v o hr h pl c).trans (z.award v o c).symm


theorem high_gap_le (o' : B.Opals S W) (c c') :
    gap (high x v s o r c A) (high x v s o' r c' A) ≤
      gap (o'.gem c' (word r A)) (o.gem c (word r A)) * (B.fuel S).ribbon (word r A) := by
  rw [z.high_formula v o hr h pl, z.high_formula v o' hr h pl, Mor.gap_gc, Mor.pull_push]
  exact (gap_anti_right le_sup_left _).trans (z.voucher_gap_le v ..)

theorem high_pull (c) :
    (changeBill x v s r A).pull (high x v s o r c A) =
      voucher x v g _ (o.gem c (word r A)) ⊔ voucher x v g _ (r.plan (word r A)) := by
  rw [z.high_formula v o hr h pl, Mor.pull_push, (z.validate v hr h pl).2]

theorem high_debt (c) :
    rdist ((changeBill x v s r A).pull (high x v s o r c A))
        (voucher x v g _ (o.gem c (word r A))) ≤
      gap (o.gem c (word r A)) (r.plan (word r A)) * (B.fuel S).ribbon (word r A) := by
  apply le_trans _ (z.voucher_gap_le v ..)
  rw [z.high_pull v o hr h pl, rdist_comm, rdist_of_le le_sup_left, gap_eq, sup_comm]

theorem high_fare (c) :
    |gap ⊤ (high x v s o r c A) - rk (o.gem c (word r A)) * (B.fuel S).ribbon (word r A)| ≤
      gap (o.gem c (word r A)) (r.plan (word r A)) * (B.fuel S).ribbon (word r A) := by
  apply le_trans _ (z.high_debt v o hr h pl c)
  rw [← z.voucher_fare v, ← Mor.epic_iff_range.mp (z.validate v hr h pl).1,
      ← Mor.push_top, Mor.gap_gc, gap, gap, top_inf_eq, top_inf_eq,
      sub_sub_sub_cancel_left, abs_sub_comm]
  exact abs_rk_sub_le_rdist ..

end Capital
end OAI.NumberTheory.Langlands.LatticeModifications.KH

