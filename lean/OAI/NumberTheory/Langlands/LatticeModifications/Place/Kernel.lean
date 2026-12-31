module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Charter
import OAI.NumberTheory.Langlands.Low.Door.Basic

/-!
# Kernel of a year / comparing passive cuts to the active charts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac

open scoped WindowOp
open Supply Low
variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {g : Foundry B S}
variable {d : Podium B} {p : Nat.Primes}

attribute [local instance] Podium.minusQ

variable {w : ℝ}

namespace Podium
variable (d)
omit [GenericKit]
omit [QLinear B.N] in
lemma pair_pad {X : B.N} (Y : B.N) {p : d.PassCut w X} {q : d.Raw w X} {hw}
    (k : d.R.door.Pair hw p q) :
    d.R.door.Pair hw (d.pad Y p) (d.padRaw hw Y q) := by
  have h := d.R.door.push (d.emb.mul X Y).hom (d.R.door.cyl (d.emb Y) k)
  unfold pad
  change d.R.door.Pair hw
    (((win w).map ((d.R.F.mul _ _).hom ≫ₐ d.R.F.map _)).push _) _
  rw [AF.map_seq, Mor.seq_push]
  exact h

lemma pair_coin (b : d.R.Back) (a : d.Tuned g) (hw : 0 < w) (u : Sigils)
    (p : d.PassCut w (B.wire S u)) (k : d.R.door.On hw p) :
    (d.gate b).Pair hw (X := d.step g u)
      ((d.stamp b a hw u).sp p) (d.coin hw g u p) := by
  rw [d.sp_eq]
  exact (d.gate_pair b hw ..).mpr (d.pair_pad _ k.pair)


lemma pair_kernel (b : d.R.Back) (hw : 0 < w) {X Y : d.armor.B.N} (f : Mor X Y) :
    (d.gate b).Pair hw ((d.watch b w).map f).ker ((d.listen w).map f).ker := by
  rw [← Mor.pull_bot, ← Mor.pull_bot]
  exact (d.gate b).pull f ((d.gate b).bot hw Y)

/-- See a narrow panel in the active minus window. -/
abbrev widen (v : Size) {X : d.armor.B.N} (p : Sb ((d.armor.eye v).eval X)) :
    Sb (d.listen v X) :=
  (d.A.op.widen v).sb p

lemma widen_ker (v : Size) {X Y : d.armor.B.N} (f : Mor X Y) :
    d.widen v ((d.armor.eye v).eval.map f).ker = ((d.listen v).map f).ker := by
  rw [← Mor.pull_bot, ← Mor.pull_bot]
  have h := (d.A.op.widen v).app_pre f (⊥)
  rw [(d.A.op.widen v).app_bot] at h
  exact h

end Podium

namespace Issuer

open CategoryTheory.Langlands

variable (t : Issuer d)

lemma widen_special (v : Size) {X : B.N} (p : t.sys.pred X) :
    d.widen v ((t.tailor.special v).sp (t.sys.toOp X p)) =
      Sb.op (X := d.A.W.eval v (d.emb X)) ((t.issue v.property).sp p) := by
  rw [t.special_toOp]
  exact d.A.armorCompare_turnCut v (Y := d.emb X) _


omit [QLinear B.N] in
lemma seed_on (hw : 0 < w) (r : (t.script S).Record) (A : Badges) :
    d.R.door.On hw (genRed w (t.seed r A)) :=
  (t.pair hw (r.plan (shade r A))).on

lemma widen_raw (v : Size) (g : Foundry B S) (r : (t.script S).Record) (A : Badges) :
    d.widen v ((t.tailor.special v).sp (g.raw _ r A)) =
      d.coin v.property g (shade r A) (genRed v (t.seed r A)) := by
  let X := B.wire S (shade r A)
  let Y := (g.ribbon.v (shade r A)).unop
  let p : t.sys.pred X := r.plan (shade r A)
  have e : d.R.door.cut v.property (genRed v (t.seed r A)) = ((t.issue v.property).sp p) :=
    (t.pair v.property p).cut
  refine (t.widen_special v (t.sys.ten.cyl Y p)).trans ?_
  rw [(t.issue v.property).sp_cyl]
  unfold Podium.coin
  rw [e]
  rfl

variable {s : g.Shop} (h : d.Charter s)
    {r : (t.script S).Record} {A : Badges} (hr : r.Sound) (ha : A ⊆ r.tray.badges)

include h hr ha

lemma note_coin (hw : 0 < w) :
    t.note s r A w = d.coin hw g (shade r A) (genRed w (t.seed r A)) :=
  let v : Size := ⟨w, hw⟩
  (d.widen_ker v (t.send s r A)).symm.trans
    ((congrArg (d.widen v) ((h.key t).ker v r A hr ha)).trans (t.widen_raw v g r A))


lemma pair_note (b : d.R.Back) (hw : 0 < w) :
    (d.gate b).Pair hw (X := d.step g (shade r A))
      ((d.stamp b h.tuned hw (shade r A)).red (t.seed r A)) (t.note s r A w) := by
  rw [t.note_coin h hr ha hw]
  exact d.pair_coin b h.tuned hw (shade r A) _ (t.seed_on hw r A)

/-- Passive minus wage. -/
lemma kernel (b : d.R.Back) (hw : 0 < w) :
    ((d.watch b w).map (t.send s r A)).ker =
      (d.stamp b h.tuned hw (shade r A)).red (t.seed r A) :=
  ((d.pair_kernel b hw _).eq (t.pair_note h hr ha b hw)).mp rfl

end Issuer
end OAI.NumberTheory.Langlands.LatticeModifications.Place
