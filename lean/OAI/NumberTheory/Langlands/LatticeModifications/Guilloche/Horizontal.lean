module

public import OAI.NumberTheory.Langlands.LatticeModifications.Guilloche.Certificate

/-!
# E-Gear. Horizontal reading as intervals

`Intervals` is the horizontal-category version of the interval claims of
`Receipt`. As well as single cuts it reads the pairs used for multiplication
as such intervals: use `Voucher.pair` passively. Also we make explicit here
that in joint appointments even that passive pair specializes through to
the visit pair reading.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Guilloche
open scoped Ac
open WireSys Couture

theorem Voucher.Specializes.emb_pair {K : Ac} [Tensor K] {S T : WireSys K}
    {A B : K} {a : Voucher S A} {b : Voucher S B} {a' : Voucher T A} {b' : Voucher T B}
    {e : S.Emb T} (h : a.Specializes e.spec a') (k : b.Specializes e.spec b') :
    (a.pair b).Specializes e.spec (a'.pair b') := by
  obtain ⟨h, h'⟩ := h
  obtain ⟨k, k'⟩ := k
  rw [e.spec_sp] at h k h' k'
  constructor <;> simp [Voucher.pair, Voucher.left, Voucher.right, h, k, h', k']

variable {Ω : Store.{0}} {book : ChartBook Ω} [Reamp.{0}]

section
variable {K : Ac.{0}} [Tensor K] {S : WireSys K} {M : PackOn book K}
  (d : RankDress S M) {A B : K} (a : Voucher S A) (b : Voucher S B)
  {V W X : d.armor.B.N} (q : Mor (d.expand A) V)

local notation "cut" => d.m.cut
local notation "c" => d.m.wire.contract
local notation "H" => ofCategory d.m.cat

structure HRedeems : Prop where
  le : cut a.nil ≤ cut a.ink
  onto : (H).map ((c).map q) (cut a.ink) = ⊤
  ker : cut a.nil = cut a.ink ⊓ (H).pre ((c).map q) ⊥

structure HDescends (q' : Mor (d.expand B) W) (f : Mor A B) (g : Mor V W) : Prop where
  ink : (H).map (d.m.wire.map f) (cut a.ink) ≤ cut b.ink
  nil : (H).map (d.m.wire.map f) (cut a.nil) ≤ cut b.nil
  comm : cut a.ink ≤ (H).pre (d.m.wire.map f ≫ₐ (c).map q' - (c).map q ≫ₐ (c).map g) ⊥

structure HLifts (f : Mor X (d.expand A)) (g : Mor X V) : Prop where
  ink : (H).map ((c).map f) ⊤ ≤ cut a.ink
  comm : (c).map f ≫ₐ (c).map q = (c).map g

variable {d a b q}
  {a' : Voucher d.port.sys A} {b' : Voucher d.port.sys B}
  (ha : a.Specializes d.special a') (hb : b.Specializes d.special b')

local notation "j" => d.console.amp.base
include ha

private lemma j_ink : j (cut a.ink) = a'.ink :=
  (d.base a.ink).symm.trans ha.ink

private lemma j_nil : j (cut a.nil) = a'.nil :=
  (d.base a.nil).symm.trans ha.nil

private lemma hRedeems
    (h : Redeems (d.armor.port ()) d.expand a' q) : HRedeems d a q where
  le := by erw [← (j).app_le_app, j_ink ha, j_nil ha]; exact h.le
  onto := by erw [← (j).app_inj, (j).app_top, (j).app_map, j_ink ha]; exact h.onto
  ker := by
    erw [← (j).app_inj, j_nil ha, (j).app_inf, (j).app_pre, (j).app_bot, j_ink ha]
    exact h.ker

private lemma hLifts {f : Mor X (d.expand A)} {g}
    (h : Lifts (d.armor.port ()) d.expand a' q f g) : HLifts d a q f g where
  ink := by erw [← (j).app_le_app, (j).app_map, (j).app_top, j_ink ha]; exact h.ink
  comm := h.comm

include hb in
private lemma hDescends {q' : Mor (d.expand B) W} {f g}
    (h : Descends (d.armor.port ()) d.expand a' b' q q' f g) :
    HDescends d a b q q' f g where
  ink := by erw [← (j).app_le_app, (j).app_map, j_ink ha, j_ink hb]; exact h.ink
  nil := by erw [← (j).app_le_app, (j).app_map, j_nil ha, j_nil hb]; exact h.nil
  comm := by erw [← (j).app_le_app, (j).app_pre, (j).app_bot, j_ink ha]; exact h.comm

end

open Supply Dust

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {g : Foundry B S} {X Y : WireSys B.N} {M : PackOn book B.N.op}
  (h : Hallway M g) (d : RankDress X.op M) (r : (B.script S X).Record)

local notation "x" => Look.y (h.look d)
local notation "v" => Look.v (h.look d)
local notation "q" => redeem x r h.shop
local notation "q₂" => redeemPair x r h.shop
local notation "C" => columns r.tray (g.mill r.tray)

structure Intervals : Prop where
  single {A} : A ⊆ r.tray.kit.tokens →
    HRedeems d (passive g r A) (q A)
  pair {A D} : A ⊆ r.tray.kit.tokens → D ⊆ r.tray.kit.tokens →
    HRedeems d ((passive g r A).pair (passive g r D)) (q₂ A D)
  unit : HLifts d (passive g r ∅) (q ∅)
    ((x).wire.unit.hom ≫ₐ (x).wire.map (C).unit) (((x).actor h.shop).book r).unit
  mul {A D E} : CatWords A D E → E ⊆ r.tray.kit.tokens →
    HDescends d ((passive g r A).pair (passive g r D)) (passive g r E)
      (q₂ A D) (q E) ((C).mul A D E) ((((x).actor h.shop).book r).mul A D E)
  stow {A} : A ⊆ r.tray.kit.tokens →
    HLifts d (passive g r A) (q A)
      ((h.shop.chart x r).stow (r.tray.cell A)) (aid _)

private lemma single_slip (A) :
    (passive g r A).Specializes d.special (slip g x v r A) := ⟨rfl, rfl⟩

theorem pair_slip (A D) :
    ((passive g r A).pair (passive g r D)).Specializes d.special
      ((slip g x v r A).pair (slip g x v r D)) :=
  Voucher.Specializes.emb_pair (e := d.direct.base)
    (single_slip h d r A) (single_slip h d r D)

theorem intervals (w : Receipt x v r h.shop) : Intervals h d r where
  single ha := hRedeems (single_slip h d r _) (w.single ha)
  pair ha hd := hRedeems (pair_slip h d r _ _) (w.pair ha hd)
  unit := hLifts (single_slip h d r _) w.unit
  mul hw he := hDescends (pair_slip h d r _ _) (single_slip h d r _) (w.mul hw he)
  stow ha := hLifts (single_slip h d r _) (w.stow ha)

local notation "j" => d.console.amp.base

theorem canonical_horizontal (k : h.Keyed (h.look d)) (hr : r.Sound)
    {A} (ha : A ⊆ r.tray.kit.tokens) :
    let P := ofCategory d.m.cat
    let cell := r.tray.cell A
    let chart := h.shop.chart x r
    let e := d.m.wire.contract.map (chart.col cell).down
    let i := d.m.wire.contract.map (chart.weave.inc cell)
    d.m.cut (passive g r A).ink = P.pre e (P.map i ⊤) ∧ d.m.cut (passive g r A).nil = P.pre e ⊥ := by
  intro P cell chart e i
  constructor
  · erw [← (j).app_inj, j_ink (single_slip h d r A), (j).app_pre, (j).app_map, (j).app_top]
    exact (canonical v k.key hr ha).1
  · erw [← (j).app_inj, j_nil (single_slip h d r A), (j).app_pre, (j).app_bot]
    exact (canonical v k.key hr ha).2

theorem pair_visit
    (z : Look M Y) (e : X.Emb Y) (T : Tray)
    {m : (B.script S X).Plan} {n : (B.script S Y).Plan}
    (k : h.Keyed (h.look d)) (l : h.Keyed z)
    (a b : Scale)
    (hu : (⟨T,m,a⟩ : (B.script S X).Record).Sound)
    (ht : (⟨T,n,b⟩ : (B.script S Y).Record).Sound)
    (plan : ∀ w, w ⊆ T.sigils → e (m w) = n w)
    {A D} (ha : A ⊆ T.kit.tokens) (hd : D ⊆ T.kit.tokens) :
    let u : (B.script S X).Record := ⟨T,m,a⟩
    let t : (B.script S Y).Record := ⟨T,n,b⟩
    let p := (passive g u A).pair (passive g u D)
    let p' := (passive g t A).pair (passive g t D)
    p.Specializes e.op.spec p' ∧ p'.Specializes z.special
      ((slip g z.y z.v t A).pair (slip g z.y z.v t D)) := by
  intro u t p p'
  have hp : p.Specializes e.op.spec p' := Voucher.Specializes.emb_pair
    (passive_specializes g e T a b hu.names plan ha)
    (passive_specializes g e T a b hu.names plan hd)
  refine ⟨hp, ?_⟩
  have start := pair_slip h d u A D
  have fin := (certificate e T d z h k l a b hu ht plan).2.2.2 A D ha hd
  have leg {J} (s : X.op.pred J) :
      (z.leg d e.spec).sp (d.special.sp s) = z.special.sp (e.op.spec.sp s) :=
    (Amplifier.liftSpec_base ..).trans (z.shine.path _)
  constructor
  · rw [← hp.ink, ← leg, start.ink]
    exact fin.ink
  · rw [← hp.nil, ← leg, start.nil]
    exact fin.nil

end OAI.NumberTheory.Langlands.LatticeModifications.Guilloche
