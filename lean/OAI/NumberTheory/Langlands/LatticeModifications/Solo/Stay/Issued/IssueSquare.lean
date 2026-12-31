module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Spire
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Joint
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued.PassiveSticker
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued.ZipCross
import OAI.NumberTheory.Langlands.WireSys.OpBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Tailor.Payout
import OAI.NumberTheory.Langlands.LatticeModifications.SlotSplit
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# The multiplication square for a pair of issued wires

Take two Pearls (one in each slot); we have an issuance to each
(see PassiveSticker), as well as at their joint Pearl.
We verify the square with the actual multiplication on both sides:
on the raw side through the very shipment used for accrual;
on the issued side as witnessed by JointYear.

Thus, annually:

        sourcePair    -- zipper -->  sourceJoint
              |                            |
          issuePair                      issue
              |                            |
        issuedPair    -- multiply --> issuedJoint

On good years this is a commuting square with horizontal isos
and vertical epis.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued

open scoped Ac
open ArithmeticIntersections Arith Supply Stereo Filter Cuisine Tide Stamp Anchor ArithmeticShtukas Choreo Emission Pair.Illum Atrise Almanac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

/-! Some elementary lemmas to use on individual years. -/

private lemma zip_iso {K : Ac.{0}} [Tensor K] {L R S U V W : K}
    {f : Mor (L ⊗ₒ R) S} {g : Mor (U ⊗ₒ V) W}
    (a : f.IsIso) (b : g.IsIso) : (zip f g).IsIso :=
  (IsoA.hom_isIso _).seq (a.iso.tensor b.iso).hom_isIso

private lemma restrict_left {A B C : Tokens} {x y : ℕ} (hx : A.slots ⊆ {x})
    (hy : B.slots ⊆ {y}) (ne : x ≠ y) (eq : A ∪ B = C) :
    C.onSlots {x} = A := by
  subst C
  ext t
  rw [Tokens.mem_onSlots, Finset.mem_union]
  refine ⟨fun a => ?_,fun ta => ⟨.inl ta,hx (Tokens.mem_slots.mpr ⟨t,ta,rfl⟩)⟩⟩
  rcases a with ⟨ta|tb,mem⟩
  · exact ta
  exact False.elim (ne ((Finset.mem_singleton.mp mem).symm.trans
    (Finset.mem_singleton.mp (hy (Tokens.mem_slots.mpr ⟨t,tb,rfl⟩)))))

private lemma bill_pane {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {g : Foundry B S} {W : WireSys B.N} {x : Tailor W} {s : g.Shop}
    {r : (B.script S W).Record} {A D H : Tokens} (q : x.Quotes s r)
    (l : Tailor.InvoiceRow r A D H) :
    Pane (Atrise.realize x.wire
        (g.lib.mul (r.tray.currencyWord A) (r.tray.currencyWord D) (r.tray.currencyWord H)))
      (((x.actor s).gear r).mul l.cat.add)
      ((x.actor s).bill r A) ((x.actor s).bill r D) ((x.actor s).bill r H) := by
  erw [Pane, Atrise.realize, Mor.seq_assoc, Tailor.bill_mul q l]
  congr 1
  exact dite_eq_left l.cat.add

/-- Map the square in the expansion to a square in the model category. -/
private lemma contract_square {C D : Ac.{0}} [Tensor C] [Tensor D]
    (F : TFun C D) {X Y Z : C} {X' Y' Z' : F.Expansion} {f : Mor (F.expand X) X'}
    {g : Mor (F.expand Y) Y'} {l : Mor (F.expand Z) Z'}
    {r : Mor (X ⊗ₒ Y) Z} {s : Mor (X' ⊗ₒ Y') Z'}
    (p : Pane (Atrise.realize F.expand r) s f g l) :
    F.map r ≫ₐ F.contract.map l =
    ((F.mul X Y).inv ≫ₐ F.contract.map f ⊗ₐ F.contract.map g) ≫ₐ
      Atrise.realize F.contract s := by
  change Pane (aid _ ≫ₐ F.expand.map r) .. at p
  rw [Mor.aid_seq] at p
  have e := p.map F.contract
  erw [Pane, Atrise.realize, TFun.contract_expand_map, Mor.seq_assoc] at e
  rw [Mor.seq_assoc, ← e]
  change _ = (F.mul X Y).inv ≫ₐ (F.mul X Y).hom ≫ₐ _
  rw [← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq]

/-! In a stationary appointment. -/

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} (P : Stay W)
  {a : S.QuakeShape} {t : Terrain P.l fun _ => a}
  {θ : Tune P.l a} {j : ℚ}
  {I : Type} {U : UFrame I}
  (m : (P.seat.script.theme I).Records)

variable [Reamp.{0}]

variable {P m}
variable (h : P.Spun θ U m)
  (x : Pearl P.playing U m θ.pair.fx) (y : Pearl P.playing U m θ.pair.fy)

section Single
variable {f : Face} (w : Pearl P.playing U m f)

abbrev source (i : I) := src P m w.toBuoy i
abbrev wire (i : I) := packet P m w.toBuoy i
abbrev issueOne (i : I) := issue P m w.toBuoy i
abbrev text (i : I) := word P m w.toBuoy i

/-- Good years for issuance. -/
structure Eligible (i : I) : Prop where
  stock : w.bag i ⊆ (m i).tray.kit.tokens
  plain : (w.bag i).Plain
  fits : (w.bag i).Fits f

lemma eligible : ∀ᶠ i in U.f, Eligible w i := by
  have g := w.valid.focal
  filter_upwards [g.allowed.valid,g.plain,g.allowed.fits] with i a b c
  exact ⟨a,b,c⟩
end Single

abbrev sourcePair (i : I) := source x i ⊗ₒ source y i
abbrev issued (i : I) := wire x i ⊗ₒ wire y i

/-- Tensor of the two issuances, passively. -/
abbrev issuePair (i : I) : Mor ((model P).wire (sourcePair x y i)) (issued x y i) :=
  ((model P).wire.mul _ _).inv ≫ₐ issueOne x i ⊗ₐ issueOne y i

/-- The multiplication shipment (also identifying the source pair). -/
abbrev shipment (i : I) : Shipment :=
  ⟨text x i, text y i, text (joinedPearl h x y) i⟩

abbrev zipCoin (i : I) :=
  W.foundry.lib.mul (text x i) (text y i) (text (joinedPearl h x y) i)

/-- The raw multiplication (including ribbon and auxiliary). -/
abbrev zipper (i : I) : Mor (sourcePair x y i) (source (joinedPearl h x y) i) :=
  zip (zipCoin h x y i) (aid _)

abbrev Fusion :=
  Mor (x.slate.tray ⊗ₒ y.slate.tray) (joinedPearl h x y).slate.tray

/-- Multiplication on issued wires (via the given fusion). -/
abbrev multiply (v : Fusion h x y) (i : I) : Mor (issued x y i) (wire (joinedPearl h x y) i) :=
  Atrise.realize (model P).wire.contract ((P.playing.beam U i).map v)

structure Square (v : Fusion h x y) (i : I) : Prop where
  left : Eligible x i
  right : Eligible y i
  joint : Eligible (joinedPearl h x y) i
  sound : (m i).Sound
  quotes : P.seat.tailor.Quotes W.shop (m i)
  ships : (shipment h x y i).Sound
  post : Stamp.post P θ m (joinedPearl h x y).toBuoy ⟨i, ()⟩ = shipment h x y i
  sourceIso : (zipper h x y i).IsIso
  targetIso : (multiply h x y v i).IsIso
  comm :
    (model P).wire.map (zipper h x y i) ≫ₐ issueOne (joinedPearl h x y) i =
    issuePair x y i ≫ₐ multiply h x y v i

variable {h x y} {v : Fusion h x y} {i : I}

lemma Square.epic (good : Square h x y v i) : (issuePair x y i).Epic :=
  ((model P).wire.mul _ _).inv_epic.seq
    ((quotient P m x.toBuoy i good.quotes good.left.stock good.left.plain).1.tensor
      (quotient P m y.toBuoy i good.quotes good.right.stock good.right.plain).1)

/-- The library factor in `zipCoin` is literally the shipment multiplication
(section orientation: inverse op on sound shipments, see `Shipment.mul_eq`). -/
lemma zipCoin_eq (h : P.Spun θ U m) (x y i) :
    let s := shipment h x y i
    zipCoin h x y i =
    zip (Book.reverse (s.mul W.bg S)) (W.foundry.ribbon.mul s.x s.y s.w) :=
  rfl

lemma zipper_iso (ready : W.foundry.Ready) (cat : (shipment h x y i).Sound) :
    (zipper h x y i).IsIso :=
  zip_iso
    (zip_iso ((ready.library _).op.mul_iso cat (by exact Finset.Subset.refl _))
      ((ready.ribbon _).mul_iso cat (by exact Finset.Subset.refl _)))
    (.aid _)

lemma post_eq (ex : Eligible x i) (ey : Eligible y i)
    (c : CatWords (x.bag i) (y.bag i) ((joinedPearl h x y).bag i)) :
    Stamp.post P θ m (joinedPearl h x y).toBuoy ⟨i, ()⟩ = shipment h x y i := by
  have a := ex.fits.slots
  rw [h.good.left] at a
  have b := ey.fits.slots
  rw [h.good.right] at b
  refine Shipment.ext ?_ ?_ rfl
  · exact congrArg (m i).tray.currencyWord (restrict_left a b h.good.ne c.eq)
  · exact congrArg (m i).tray.currencyWord (restrict_left b a h.good.ne.symm
      ((Finset.union_comm ..).trans c.eq))

/-- Tensor with the auxiliary, then compose with packaging. -/
private lemma fire_pane (q : P.seat.tailor.Quotes W.shop (m i))
    (l : Tailor.InvoiceRow (m i) (x.bag i) (y.bag i) ((joinedPearl h x y).bag i))
    (p : Pane
      (zip ((P.seat.actor.gear (m i)).mul l.cat.add)
        (P.seat.tailor.wire.mul (x.aux i) (y.aux i)).hom)
      ((P.playing.beam U i).map v) (x.pack i) (y.pack i) ((joinedPearl h x y).pack i)) :
    Pane (Atrise.realize (model P).wire.expand (zipper h x y i))
      ((P.playing.beam U i).map v)
      (shot P m x.toBuoy i).fire (shot P m y.toBuoy i).fire
      (shot P m (joinedPearl h x y).toBuoy i).fire := by
  have mlt := Pane.mul_inv (zipCoin h x y i) (aid (x.aux i ⊗ₒ y.aux i)) P.seat.tailor.wire
  have eq : Atrise.realize P.seat.tailor.wire (aid (x.aux i ⊗ₒ y.aux i)) =
      (P.seat.tailor.wire.mul _ _).hom := by
    rw [Atrise.realize, AF.map_aid, Mor.seq_aid]
  rw [eq] at mlt
  exact mlt.seq (((bill_pane q l).spectator _).seq p)

theorem square [Lander.PrintedKit]
    (ready : W.foundry.Ready) (key : P.seat.tailor.Key W.shop)
    (yr : JointYear h x y v) :
    ∀ᶠ i in U.f, Square h x y v i := by
  obtain ⟨_,age,-⟩ := h.age
  filter_upwards [eligible x,eligible y,eligible (joinedPearl h x y),age.sound,yr]
    with i ex ey ez sound ⟨c,iso,p⟩
  have q := key.quotes sound
  have l : Tailor.InvoiceRow (m i) (x.bag i) (y.bag i) ((joinedPearl h x y).bag i) :=
    ⟨sound,c,ex.plain,ey.plain,ez.plain,ez.stock⟩
  refine ⟨ex,ey,ez,sound,q,l.words,post_eq ex ey c,zipper_iso ready l.words,?_,?_⟩
  · exact (IsoA.hom_isIso _).seq ((model P).wire.contract.map_isIso iso)
  · exact contract_square _ (fire_pane q l p)

/-! Reading rectangle coupons. -/

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [Reamp] in
private lemma map_reverse {C : Ac.{0}} [Tensor C] (R : WireSys C)
    {X Y : C} {f : Mor X Y} (iso : f.IsIso) (p : R.pred X) :
    R.op.map (Book.reverse f) (R.toOp _ p) = R.toOp _ (R.map f p) := by
  rw [Book.reverse, dite_eq_left iso]
  exact congrArg (R.toOp _) (R.map_hom iso.iso p).symm

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [Reamp] in
private lemma pre_after_map {C : Ac.{0}} [Tensor C] (R : WireSys C)
    {X Y : C} (e : IsoA X Y) (p : R.pred X) :
    R.pre e.hom (R.map e.hom p) = p :=
  (R.map_hom e.symm _).symm.trans (R.map_inv_hom _ _)

section
variable {f : Face} (w : Pearl P.playing U m f)

abbrev held (i : I) := film P m w.toBuoy i

/-- Specialized floor: negative of turned ordinary cut (with spectators). -/
abbrev curb (i : I) := held w i (P.turn ((m i).plan (text w i)))

lemma curb_eq (ew : Eligible w i) (q : P.seat.tailor.Quotes W.shop (m i)) :
    negative P (issueOne w i) ⊥ = curb w i := by
  rw [negative,issueOne,Mor.pull_bot,(quotient _ _ _ _ q ew.stock ew.plain).2]
  change P.turn.op ((model P).read _) = _
  rw [WireSys.Model.read_cut,tape]
  erw [P.turn.op.app_cyl,P.turn.op.app_cyl]
  rfl
end

lemma Square.curb (s : Square h x y v i) :
    negative P (issuePair x y i) ⊥ =
      cross P.out.sys.op (curb x i) (curb y i) := by
  have epic := (quotient _ _ _ _ s.quotes s.left.stock s.left.plain).1
  rw [← curb_eq x s.left s.quotes, ← curb_eq y s.right s.quotes,
    negative, issuePair, wire_kernel _ _ _ epic, emb_cross]

lemma Square.rectangle (s : Square h x y v i) (ready : W.foundry.Ready)
    (p : P.out.Cuts S (text x i)) (q : P.out.Cuts S (text y i)) :
    P.out.sys.op.pre (zipper h x y i)
      (held (joinedPearl h x y) i
        ((shipment h x y i).freight S P.out.sys p q)) =
    cross P.out.sys.op (held x i p) (held y i q) := by
  refine Eq.trans ?_ (pre_after_map P.out.sys.op s.sourceIso.iso _)
  congr 1
  symm
  change P.out.sys.op.map (zipper ..) _ = _
  have mul : ((shipment h x y i).mul W.bg S).IsIso := by
    rw [Shipment.mul_eq _ _ _ s.ships]
    exact (IsoA.hom_isIso _)
  unfold held film
  erw [zipper,zipCoin_eq,zip_cross _ _ _ (.aid _),
    zip_cross _ _ _ ((ready.ribbon _).mul_iso s.ships (by exact Finset.Subset.refl _)),
    ← rectangle_negative,map_reverse _ mul]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued
