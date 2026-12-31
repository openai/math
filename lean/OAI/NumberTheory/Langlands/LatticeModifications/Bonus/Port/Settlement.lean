module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Accounts
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Drum
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Packet
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender
import OAI.NumberTheory.Langlands.CatExact
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Gantry
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Compensation

/-!
# Postmarks and vacuum receipts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus

open _root_.CategoryTheory DG Emission PIT Supply Filter

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable [Serre.Available.{0}]

namespace Port
variable (P : Port K T)
open Shuttle

abbrev st := P.H.st
abbrev packet := P.bill.edict.Packet
abbrev slip := P.bill.stamp.batch
abbrev tile (a : P.V) (p : P.packet) := (P.slip.mul a.val.box).mul p.val.box

/-- Vacuum endowment acquired via Wisp. -/
def Kitty : Prop :=
  ∀ z : P.V, z.val.width = 0 → (∀ i, (P.M.bench i).rank (z.val.aux i) = 1) →
    ∃ u, Filler.Full P.st z.val.box P.v.lamp u ∧ Tape.Uses u P.U P.H.region

structure Funds : Prop where
  kitty : P.Kitty
  stock : WellStocked P.U P.st.K P.F
  roles : HasRole P.U P.H.roles
  balanced (i) : (P.v.lamp i).Balanced
  setup : P.bill.Setup
  card {x t} : Swarm P.st x t → CardOK P.U P.v t

variable {P} {a b c : P.V}

/-- Stamp any through matrix at the packet. -/
abbrev print (f : MX P.M a.val.box b.val.box) (p : P.packet) :
    MX P.M (P.tile a p) (P.tile b p) :=
  (f.wl P.slip).wr p.val.box

abbrev ink (f : MX P.M a.val.box b.val.box) (p : P.packet) :
    card P.U P.v (P.tile a p) ⟶ card P.U P.v (P.tile b p) :=
  postmark P.U P.v (print f p)

lemma paint_eq (f : P.Shot a b) (p : P.packet) :
    P.paint f p = ink f.mx p := rfl

lemma ink_congr {f g : MX P.M a.val.box b.val.box}
    (h : ∀ᶠ i in P.U.f, flood P.v f i = flood P.v g i) (p : P.packet) :
    ink f p = ink g p := by
  refine postmark_congr (h.mono ?_)
  intro i e
  unfold print
  rw [flood_wr, flood_wr, flood_wl, flood_wl, e]

lemma agree {f g : P.Shot a b} (h : P.Same f g) (p : P.packet) :
    P.paint f p = P.paint g p := by
  rw [paint_eq,paint_eq]
  refine ink_congr (h.mono ?_) p
  intro i e
  funext j k
  apply Car.ext
  exact e

lemma zero (p : P.packet) : P.paint (a := a) (b := b) 0 p = 0 := by
  rw [paint_eq]
  unfold ink print
  rw [Shoot.mx_zero, MX.wl_zero, MX.wr_zero]
  exact postmark_zero

lemma add (f g : P.Shot a b) (p : P.packet) :
    P.paint (f+g) p = P.paint f p + P.paint g p := by
  rw [paint_eq, paint_eq, paint_eq]
  unfold ink print
  rw [Shoot.mx_add, MX.wl_add, MX.wr_add]
  exact postmark_add _ _

namespace Funds
variable (h : P.Funds)
include h

lemma ok {a : P.V} {p : P.packet} (x : P.live a p) :
    CardOK P.U P.v (P.tile a p) := by
  have lit := (h.setup.context (P.key a)).lit (h := P.F.plainHead)
    (P.bill.edict.packet_parcel p) (h.setup.use (P.key a) p) x
  exact h.card (lit.valuable le_rfl P.F.plainHead_valid).swarm

lemma id {p} (x : P.live a p) :
    P.paint (a := a) (b := a) (Shoot.id _ _) p = 𝟙 _ := by
  rw [paint_eq]
  unfold ink print
  erw [Shoot.mx_id, MX.wl_id, MX.wr_id]
  exact postmark_id (h.ok x)

lemma seq (f : P.Shot a b) (g : P.Shot b c) {p}
    (x : P.live a p) (y : P.live b p) (z : P.live c p) :
    P.paint (f.seq g) p = P.paint f p ≫ P.paint g p := by
  rw [paint_eq, paint_eq, paint_eq]
  unfold ink print
  rw [Shoot.mx_seq, MX.wl_seq, MX.wr_seq]
  exact postmark_seq (h.ok x) (h.ok y) (h.ok z) _ _

end Funds

def drum (a : P.V) (p : P.packet) : Context P.M Idle where
  stamp := P.bill.stamp
  pre := a.val.sheet 0 * p.val

lemma drumLive {a : P.V} {p : P.packet} (x : P.live a p) :
    P.F.White (drum a p).sheet.tag.width := by
  have l : P.F.plainHead.Live (drum a p).sheet.tag := by
    change P.F.plainHead.Live (_ + ((a.val.sheet (0 : Idle)).tag + p.val.tag))
    rw [← add_assoc]
    exact x
  exact (P.F.plainHead_valid.bright l).1

namespace Funds
variable (h : P.Funds)
include h

lemma rightFresh (p : P.packet) {A} (w : Usage P.U P.st.K P.F P.H.roles A) :
    ∀ᶠ i in P.U.f, Disjoint (A i) (p.val.box.use i) := by
  filter_upwards [h.setup.roles, w.roles, (P.bill.edict.packet_parcel p).usage.roles]
    with i d a b
  exact Finset.disjoint_left.mpr fun t x y => Set.disjoint_left.mp d (a t x) (b t y)

lemma safe (z : P.V) (fresh : ∀ᶠ i in P.U.f, Disjoint (a.val.w i) (z.val.w i))
    {p} (x : P.live a p) :
    Filler.Context P.st z.val.box (drum a p).sheet.box := by
  refine safeCash ?_ ?_ (drumLive x)
  · have t := a.property.parcel (0 : Idle)
    have r := t.free.mul (P.bill.edict.packet_parcel p).free (h.rightFresh p t.usage)
    exact ⟨h.setup.stamp.1,r,h.setup.stamp.2 _ r.allowed r.usage.spare⟩
  · rw [Grain.box_use]
    have w := z.property.usage
    refine ⟨?_,h.setup.stamp.2 _ w.toAllowed w.spare⟩
    rw [← Grain.box_use (x := a.val)] at fresh
    filter_upwards [fresh, h.rightFresh p w, (a.property.parcel (0 : Idle)).clean.use_mul
      (P.bill.edict.packet_parcel p).clean] with i l r sub
    exact (Finset.disjoint_union_left.mpr ⟨l,r.symm⟩).mono_left sub

end Funds

lemma redraw (f : MX P.M a.val.box b.val.box)
    (uses : f.Uses P.U P.H.region) (width : ∀ᶠ i in P.U.f, a.val.year i ≤ b.val.year i) :
    ∃ d : P.Old a b, ∀ p, P.paint d.shoot p = ink f p := by
  let g : P.Shot a b := fun i => f.val i (P.v.mask i) () ()
  have ok : P.H.Legal g :=
    ⟨width,Eventually.mono uses (fun _ u => u _ _ _), .of_forall (fun _ => trivial)⟩
  refine ⟨⟨g,ok⟩, fun p => ?_⟩
  rw [paint_eq]
  refine ink_congr (.of_forall fun i => ?_) _
  funext j k
  cases j; cases k; rfl

omit [Serre.Available] in
private lemma take {C : Type} [SmallCategory C] {A B A' B' : C}
    {i : A ≅ A'} {j : B ≅ B'} {f : A ⟶ B} {g : A' ⟶ B'}
    (e : f ≫ j.hom = i.hom ≫ g) (h : IsIso g) : IsIso f := by
  rw [show f = i.hom ≫ g ≫ j.inv by rw [← Category.assoc, ← e, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]]
  infer_instance

abbrev boot (a : P.V) :
    Wrap (M := P.M) P.U a.val.box (a.val.box.mul (Filler.origin P.M)) :=
  (Wrap.rib (.right _)).symm

/-- A full vacancy into a fresh padding word gives a current-width edge
testing invertibly on every live plate of the pair. -/
lemma Funds.cash (h : P.Funds)
    (z : P.V) (zero : z.val.width = 0) (unit : ∀ i, (P.M.bench i).rank (z.val.aux i) = 1)
    (fresh : ∀ᶠ i in P.U.f, Disjoint (a.val.w i) (z.val.w i))
    (w : Wrap (M := P.M) P.U b.val.box (a.val.box.mul z.val.box))
    (width : ∀ᶠ i in P.U.f, a.val.year i ≤ b.val.year i) :
    ∃ d : P.Old a b, ∀ {p}, P.live a p → P.live b p → IsIso (P.paint d.shoot p) := by
  obtain ⟨u, full, uses⟩ := h.kitty z zero unit
  have uses' : (FareNeutral.tag u).Uses P.U P.H.region :=
    Eventually.mono uses (fun _ e _ => e)
  obtain ⟨d,e⟩ := redraw _ ((boot a).cast_uses w (uses'.wl _)) width
  refine ⟨d, fun {p} x y => ?_⟩
  rw [e]
  have s := Wrap.dress_square P.slip p.val.box (boot a) w (FareNeutral.tag u)
  apply take (s.comm (h.ok x) (h.ok y))
  refine (Ac.isIso_iff _).mpr ?_
  exact FareNeutral.neutral _ h.balanced _
    (((boot a).dress P.slip p.val.box).ok (h.ok x))
    ((w.dress P.slip p.val.box).ok (h.ok y)) (full _ (h.safe z fresh x))

end Port
end OAI.NumberTheory.Langlands.LatticeModifications.Bonus

/-!
# Solvency via width padding
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus

open _root_.CategoryTheory DG Emission PIT Supply Filter

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable [Serre.Available.{0}]

namespace Port
variable (P : Port K T)
open Shuttle

variable {P}
open scoped Ac

namespace Funds
variable (h : P.Funds)
include h

/-- Take a fresh word of year widths exactly the excess of `a`. -/
lemma padding (a b : P.V) :
    ∃ z : P.V, z.val.width = 0 ∧ (∀ i, (P.M.bench i).rank (z.val.aux i) = 1) ∧
      (∀ᶠ i in P.U.f, Disjoint (b.val.w i) (z.val.w i)) ∧
      ∀ᶠ i in P.U.f, z.val.year i = a.val.year i - a.val.width := by
  obtain ⟨l,L⟩ := h.stock.has_heading
  have w : Approaches P.U P.F a.val.year a.val.width := a.property.width
  let y i := a.val.year i - a.val.width
  have fee : Approaches P.U P.F y 0 :=
    ⟨P.F.supports_zero, w.current.mono fun _ t => t.sub w.supports,
      w.le.mono fun _ => sub_nonneg.mpr,
      by simpa using w.tendsto.sub_const a.val.width⟩
  have Wa := L.leading.wallet a.property.usage.valid w
  have Wb := Wallet.const L.leading.growing w.supports
  have wallet : Wallet P.U P.F l y := by
    refine Wallet.of_tendsto L.leading.growing fee.current ?_ fee.tendsto
    filter_upwards [Wa.grid,Wb.grid] with i u v c
    exact (u c).sub (v c)
  have t := b.property.usage
  obtain ⟨X,u,r⟩ := L.leading.refill h.roles t.spare.batchSpare t.valid wallet
  let z : Grain P.M.N := ⟨X,0,fun i => tUnit _⟩
  have cost : z.year =ᶠ[P.U.f] y := r.mono fun _ e => e.2.2
  have wt (i) : (P.M.bench i).rank (z.aux i) = 1 := (P.M.bench i).rank_unit
  have g : P.H.Grown z :=
    ⟨u, fee.congr cost.symm, 1, .of_forall fun i => (wt i).le⟩
  exact ⟨⟨z,g⟩, rfl, wt, r.mono (fun _ e => e.1.disjoint), cost⟩

omit h in
lemma follow {b c : P.V} (e : c.val.width = b.val.width) {p} :
    P.live b p → P.live c p := by
  change P.F.White (_ + b.val.width + p.val.tag.width) →
    P.F.White (_ + c.val.width + p.val.tag.width)
  rw [e]
  exact fun t => t

lemma coupon {a b} (f : P.Edge a b) : Nonempty (P.Coupon f) := by
  obtain ⟨z,zero,unit,fresh,fee⟩ := h.padding a b
  let c : P.V := ⟨_, Dress.grown b.property z.property fresh⟩
  have eq : c.val.width = b.val.width := by
    change b.val.width + z.val.width = _
    rw [zero,add_zero]
  have y : ∀ᶠ i in P.U.f, c.val.year i = b.val.year i + z.val.year i :=
    Dress.year fresh
  have wide : ∀ᶠ i in P.U.f, b.val.year i ≤ c.val.year i := by
    have u : ∀ᶠ i in P.U.f, z.val.width ≤ z.val.year i := z.property.width.le
    rw [zero] at u
    filter_upwards [y,u] with i v t
    exact (le_add_of_nonneg_right t).trans v.ge
  obtain ⟨d,iso⟩ := h.cash z zero unit fresh (Dress.unpack fresh) wide
  have width : ∀ᶠ i in P.U.f, a.val.year i ≤ c.val.year i := by
    filter_upwards [y,fee,b.property.width.le] with i v e t
    rw [v,e,add_comm,sub_add_eq_add_sub]
    exact le_sub_iff_add_le.mpr (add_le_add_right (f.width.trans t) _)
  have legal : P.H.Legal (f.shoot.seq d.shoot) := by
    refine ⟨width,?_,.of_forall (fun _ => trivial)⟩
    filter_upwards [f.supports,d.legal.supports] with i x y
    exact supports_seq _ x y
  exact ⟨⟨c,d,⟨_,legal⟩,rfl,fun x => ⟨follow eq x, iso x (follow eq x)⟩⟩⟩

theorem solvent : P.Solvent where
  ident _ := ⟨⟨_,le_rfl,.of_forall (fun _ => supports_id ..)⟩,rfl⟩
  enlarge {a b} d :=
    ⟨⟨_,a.property.width.le_of_le b.property.width d.legal.width,d.legal.supports⟩,rfl⟩
  agree := agree
  zero := zero
  add := add
  id := h.id
  seq := h.seq
  coupon := h.coupon

end Funds
end Port
end OAI.NumberTheory.Langlands.LatticeModifications.Bonus

/-!
# Bonus law at a bare station
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus

open _root_.CategoryTheory DG Emission PIT Supply Filter

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable [Serre.Available.{0}]

namespace Port
variable (P : Port K T)
open Shuttle


variable [CastLaw] [DayLaw] [CanvasLaw] [Bare.Hand]

lemma settlement (h : P.Valid) (wisp :
    Aboard P.st P.v.lamp → (∀ i, (P.v.lamp i).Balanced) →
    (∀ᶠ i in P.U.f, (P.M.bench i).S.Bank (P.H.region i)) → P.Kitty) :
    ∃ e : P.Extension, e.Certified := by
  obtain ⟨_,_,_,a⟩ := h
  have z : P.Funds :=
    { kitty := wisp a.aboard a.lamp a.scenery.regionSeed
      stock := a.aboard.stock
      roles := a.scenery.rolesSeed.has
      balanced := a.lamp
      setup := a.prod.toSetup
      card := fun swarm => Bare.Hand.bounded a.dock swarm }
  exact certified a.prod.valid z.solvent

end Port
end OAI.NumberTheory.Langlands.LatticeModifications.Bonus
