module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry
public import OAI.NumberTheory.Langlands.LatticeModifications.VendorVault
public import OAI.NumberTheory.Langlands.LatticeModifications.Guilloche.Cols
public import OAI.NumberTheory.Langlands.LatticeModifications.Guilloche.Spine
import OAI.NumberTheory.Langlands.LatticeModifications.Guilloche.Null
import OAI.NumberTheory.Langlands.LatticeModifications.Safe
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure

/-!
# E-Gear. Economic receipts for each record
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Guilloche
open scoped Ac
open Supply Dust

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} (g : Foundry B S)
  {W : WireSys B.N} (x : Tailor W) (v : x.a.View)
  (r : (B.script S W).Record)

/-- **Passive** column economics of a signed page. -/
def passive (A : Tokens) : Voucher W.op ((columns r.tray (g.mill r.tray)).v A) :=
  let c := r.tray.cell A
  ⟨g.ink W r c, g.nulls W r c.G (fun _ : Bits c.G => c.A)⟩

/-- **Viewer** vouchers, via specialization of those predicates. -/
def slip (A : Tokens) : Voucher (x.port v).sys ((columns r.tray (g.mill r.tray)).v A) :=
  ⟨(x.special v).sp (passive g r A).ink,
   (x.special v).sp (passive g r A).nil⟩

variable {g}

abbrev redeem (s : g.Shop) (A : Tokens) :
    Mor (x.wire ((columns r.tray (g.mill r.tray)).v A)) (((x.actor s).book r).v A) :=
  (s.chart x r).draw (r.tray.cell A)

abbrev redeemPair (s : g.Shop) (A D : Tokens) :=
  (x.wire.mul ..).inv ≫ₐ redeem x r s A ⊗ₐ redeem x r s D

/-- Economics of all the signed Gear pages at a record. -/
structure Receipt (s : g.Shop) : Prop where
  single {A} : A ⊆ r.tray.kit.tokens →
    Redeems (x.a.port v) x.wire (slip g x v r A) (redeem x r s A)
  pair {A D} : A ⊆ r.tray.kit.tokens → D ⊆ r.tray.kit.tokens →
    Redeems (x.a.port v) x.wire ((slip g x v r A).pair (slip g x v r D))
      (redeemPair x r s A D)
  unit : Lifts (x.a.port v) x.wire (slip g x v r ∅) (redeem x r s ∅)
    (x.wire.unit.hom ≫ₐ x.wire.map (columns r.tray (g.mill r.tray)).unit)
    ((x.actor s).book r).unit
  mul {A D C} : CatWords A D C → C ⊆ r.tray.kit.tokens →
    Descends (x.a.port v) x.wire ((slip g x v r A).pair (slip g x v r D))
      (slip g x v r C) (redeemPair x r s A D) (redeem x r s C)
      ((columns r.tray (g.mill r.tray)).mul A D C) (((x.actor s).book r).mul A D C)
  stow {A} : A ⊆ r.tray.kit.tokens →
    Lifts (x.a.port v) x.wire (slip g x v r A) (redeem x r s A)
      ((s.chart x r).stow (r.tray.cell A)) (aid _)
  balanced {A D} : A ⊆ r.tray.kit.tokens → D ⊆ r.tray.kit.tokens →
    (slip g x v r A).Balanced (slip g x v r D)
  book : Book.Agrees r.tray.kit.tokens
    ((x.actor s).gear r).book ((x.actor s).book r)
  deposit {A} : A ⊆ r.tray.kit.tokens →
    ArrowEq ((x.actor s).deposit r r.tray (deg A)) ((s.chart x r).stow (r.tray.cell A))
  withdraw {A} : A ⊆ r.tray.kit.tokens →
    ArrowEq ((x.actor s).withdraw r r.tray (deg A)) (redeem x r s A)

private lemma cob {K : Ac.{0}} [Tensor K] {X V : K}
    (p : WireSys K) (u : Spine X V) :
    p.pre (u.e ≫ₐ (aid _ - u.r ≫ₐ u.i)) ⊥ =
      p.pre u.e (p.map u.i ⊤) := by
  rw [p.pre_seq]
  congr 1
  apply le_antisymm
  · let f := aid _ - u.r ≫ₐ u.i
    have h : aid _ = f + u.r ≫ₐ u.i := (sub_add_cancel ..).symm
    calc
      _ = p.map (f + u.r ≫ₐ u.i) (p.pre f ⊥) := by rw [← h, p.map_aid]
      _ ≤ _ := (p.map_add_le ..).trans (sup_le ((p.map_pre_le ..).trans bot_le)
        (by rw [p.map_seq]; exact p.map_mono _ le_top))
  · rw [← p.map_le_iff, ← p.map_seq, Mor.seq_sub, ← Mor.seq_assoc, u.ir]
    simp

variable {x r} {s : g.Shop}

private abbrev model (hx : x.Key s) (hr : r.Sound) {A} (h : A ⊆ r.tray.kit.tokens) :
    Spine (x.wire ((columns r.tray (g.mill r.tray)).v A)) (((x.actor s).book r).v A) :=
  let c := r.tray.cell A
  let e := (s.chart x r).col c
  let w := (s.chart x r).weave
  let valid := hx.shiny.valid r hr
  let fits := hr.names.fits h
  ⟨_, e.down, e.up, valid.quotient.col fits.sub, w.inc c, w.retract c, valid.signed.split fits⟩

private lemma voucher (hx : x.Key s) (hr : r.Sound) {A} (h : A ⊆ r.tray.kit.tokens) :
    slip g x v r A = (model hx hr h).voucher (x.a.port v) x.wire := by
  let c := r.tray.cell A
  have fits := hr.names.fits h
  apply Voucher.ext
  · refine (hx.mark v r c hr fits).symm.trans ?_
    rw [Costume.blot, ← Mor.pull_bot]
    exact cob (x.a.port v).sys (model hx hr h)
  · refine (nulls hx v r c.G (fun _ : Bits c.G => c.A) hr (fun _ => fits.sub)).symm.trans ?_
    rw [← Mor.pull_bot]; rfl

private lemma product (hx : x.Key s) (hr : r.Sound) {A D}
    (ha : A ⊆ r.tray.kit.tokens) (hd : D ⊆ r.tray.kit.tokens) :
    redeemPair x r s A D = ((model hx hr ha).multiply x.wire (model hx hr hd)).redeem :=
  (Spine.redeem_multiply x.wire (model hx hr ha) (model hx hr hd)).symm

theorem receipt (hx : x.Key s) (hr : r.Sound) : Receipt x v r s := by
  have : ChartKit := chartKit
  have safe := hx.shiny.toReady.safe hr
  have cmp := down hr.names safe.valid.quotient
  have inc := Tray.inc_isHom hr.names safe.valid.signed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, safe.agrees, fun h => safe.deposit h, fun h => safe.withdraw h⟩
  · intro A ha
    rw [voucher v hx hr ha]
    exact Spine.redeems _ _ (model hx hr ha)
  · intro A D ha hd
    rw [voucher v hx hr ha, voucher v hx hr hd, Spine.pair, product hx hr ha hd]
    exact Spine.redeems ..
  · have h := Finset.empty_subset r.tray.kit.tokens
    rw [voucher v hx hr h]
    apply Spine.lifts _ _ (model hx hr h)
    rw [Mor.seq_assoc]
    refine Eq.trans (congrArg (x.wire.unit.hom ≫ₐ ·) cmp.unit) ?_
    exact (x.wire.unit.hom_inv_seq _).trans inc.unit.symm
  · intro A D C cat hc
    have ha := cat.left.trans hc
    have hd := cat.right.trans hc
    rw [voucher v hx hr ha, voucher v hx hr hd, voucher v hx hr hc, Spine.pair, product hx hr ha hd]
    exact Spine.descends _ _
      ((model hx hr ha).multiply x.wire (model hx hr hd)) (model hx hr hc) _
      (cmp.mul cat hc) (inc.mul cat hc).symm
  · intro A ha
    rw [voucher v hx hr ha]
    let u := model hx hr ha
    apply Spine.lifts _ _ u
    change (u.i ≫ₐ u.s) ≫ₐ u.e = aid _ ≫ₐ u.i
    simp [u.se]
  · intro A D ha hd
    rw [voucher v hx hr ha, voucher v hx hr hd]
    exact Spine.balanced ..

/-- At the viewer, the single voucher is the canonical interval: pull the
signed inclusion and zero back along the column quotient. -/
theorem canonical (hx : x.Key s) (hr : r.Sound) {A} (ha : A ⊆ r.tray.kit.tokens) :
    let P := (x.a.port v).sys
    let c := r.tray.cell A
    let e := ((s.chart x r).col c).down
    let i := (s.chart x r).weave.inc c
    (slip g x v r A).ink = P.pre e (P.map i ⊤) ∧ (slip g x v r A).nil = P.pre e ⊥ := by
  intro P c e i
  rw [voucher v hx hr ha]
  exact ⟨rfl, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Guilloche
