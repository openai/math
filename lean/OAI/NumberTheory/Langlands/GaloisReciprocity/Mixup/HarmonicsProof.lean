module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Socket
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.SystemAPI.InverseAPI
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal
import OAI.NumberTheory.Langlands.PP.Prod
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Dilation

/-!
# Harmonics theorem via slot fusion

`harmonicsAPI` from Slot.SystemAPI.

## Binary overlap through a repeated slot

One of the two recital transports to the common tape is of `HomeLane`
type, the other a `Socket.guest`. The two are on opposite sides of a
swap, so Slot's product laws give the desired unary overlaps.

Binary overlap of a unary x with a binary y: pass to right arity-2
repeat, so both cuts become unary on a larger swap and the same law
applies. At width-zero, `Cable` is bijective (`Socket.Repeat.iso`).
Guest-side y is transferred correctly by `Repeat.transfer`. Left
(home) x×x is sent *into* repeated home x by columns; then compare ranks.

We don't have to make cable choices consistent across all arities,
nor do the two directions of naturality need to have any a priori
compatibility: apply once forward, and once in reverse.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Mixup
open ArithmeticIntersections Packet Arith Slot
open scoped Ac
open Ranked

abbrev pair := bip Mat.one Mat.one

private lemma num : Fintype.card (Idx pair) = 2 := by
  decide

private lemma left :
    Mat.iota (Mat.left default) = (bip.inl : Mor Mat.one pair) :=
  Mat.ext fun i j => by rw [Mat.get_iota, Mat.get_inl, Subsingleton.elim j default]

private lemma right :
    Mat.iota (Mat.right default) = (bip.inr : Mor Mat.one pair) :=
  Mat.ext fun i j => by rw [Mat.get_iota, Mat.get_inr, Subsingleton.elim j default]

private lemma rk₂ (F : Palette) (x : F.Single) :
    rk (F.prod x x) = rk x + rk x :=
  F.len.prod _ _

section
variable {R : Arith}

private lemma whisk (K K' A : R.Bundle) (f : Mor K.obj K'.obj) (y : A.Cut) :
    ((K.tensor A).map (K'.tensor A) (f ⊗ₐ aid _)).push ((tLeft K.gen).sub y)
    ≤ (tLeft K'.gen).sub y := by
  rw [Bundle.map_tensor,Bundle.map_aid, ← Sb.top_tensor, ← Sb.top_tensor,
    Sb.push_tensor,Mor.aid_push]
  exact Sb.tensor_mono le_top le_rfl

private lemma splice_prod (K K' A : R.Bundle)
    (g : Idx pair → Mor K.obj K'.obj)
    (F : Palette) (p : F.Hom (K.tensor A).arrayPP)
    (x : F.Single) (y : A.Cut) (e : p x = (tLeft K.gen).sub y) :
    (((K.tensor A).array pair).map (K'.tensor A) (Cable.splice K K' g A)).push (p (F.prod x x))
    ≤ (tLeft K'.gen).sub y := by
  have step (i : Idx pair) :
      (((K.tensor A).array pair).map (K'.tensor A) (Cable.splice K K' g A)).push
        ((K.tensor A).arrayPP.map (Mat.iota i) (p x)) ≤ (tLeft K'.gen).sub y := by
    rw [e]
    change Mor.push _ (((K.tensor A).map ((K.tensor A).array pair)
      ((K.tensor A).objArrayMat (Mat.iota i))).push _) ≤ _
    erw [← Mor.seq_push,Bundle.map_seq_map,Cable.iota_splice]
    exact whisk ..
  rw [F.prod_eq_sup,p.app_sup, p.app_map, p.app_map]
  erw [Mor.push_sup, ← left, ← right]
  exact sup_le (step _) (step _)

end

variable {L : ℝ} {f : Fixture L} {v : Venue f} {t : Terrain} {D E : Desk t}
  {b : Broadcast v D} {c : Broadcast v E}
variable {s : Setup v t}

lemma single (b : Broadcast v D) (x : D.F.Single) :
    Uniform (A := b.T) (b.showAt.glyph x) (rk x) :=
  ⟨b.laws.warm.pure x,b.laws.rank x⟩

private lemma two (b : Broadcast v D) : (b.T.array pair).mult = 2 := by
  rw [ETape.array_mult, num, b.unit, mul_one]
  norm_num

private lemma double (b : Broadcast v D) (y : D.F.pred pair) :
    Uniform (b.showAt.glyph y) (rk y / 2) :=
  ⟨b.laws.warm.pure y,fun X w => by rw [b.laws.rank y,two,b.unit]; ring⟩

namespace Socket

variable {p : Socket s b c}


private lemma pushed {C : Ac} [Abel C] [Measured C] {A B : C}
    {f : Mor A B} (hf : f.Monic) (x : Sb A) : rk (f.push x) = rk x :=
  (len C).sb_push_monic hf _

lemma column_pair (r : p.Repeat pair) (x : D.F.Single) (X : t.Frame L) :
    (r.cable.line X 0).push (p.l.lane.over.glyph (D.F.prod x x) X 0) =
      home v.B.P s.m r.K b.T X 0 (b.showAt.glyph x X 0) := by
  apply eq_of_le_of_rk_ge
  · exact splice_prod p.l.K r.K ((s.bare b).S X 0) r.g
      D.F (p.l.lane.over.generic X 0) x (s.m.g.sub (b.showAt.glyph x X 0))
      (p.l.lane.single X 0 x)
  have h : r.T.mult = 2 :=
    show r.K.rank * b.T.mult = 2 by rw [r.rank, two, b.unit, mul_one]
  rw [pushed (r.iso X).monic, ← r.lane.single]
  erw [r.lane.laws.rank, p.l.lane.laws.rank, rk₂]
  erw [p.l.unit, h]
  exact le_of_eq (by ring)

lemma Wired.binary [FitKit] (w : p.Wired) (x : D.F.Single) (y : E.F.pred pair) (X) :
    rk (p.l.lane.over.glyph (D.F.prod x x) X 0 ⊓ p.guest.glyph y X 0) =
      rk x * rk y * X.val.mass := by
  obtain ⟨r⟩ := w pair ⟨Mat.left default⟩
  have ey : (r.cable.line X 0).push (p.guest.glyph y X 0) =
      r.sw.foreign X (c.showAt.glyph y X 0) :=
    (congrArg _ ((p.zip.glyph_zero p.l.fits p.r.lane.over y X).trans (r.transfer y X))).trans
      ((r.iso X).epic.push_pull _)
  erw [← pushed (r.iso X).monic, (r.iso X).monic.push_inf, ey, column_pair,
    r.laws.product (single b x) (double c y)]
  rw [two,b.unit]
  ring

end Socket

open Blend

private lemma move_sp (s : Setup v t) (P : v.B.P.Valid)
    (p : Nat.Primes) {a b} (ab : a ≤ b) (A : v.B.R.Bundle) (x : A.Cut) :
    (s.m.reduceHom (v.B.P.place p) (v.B.P.place p) a b A.obj).push
      (s.m.c.sub (v.B.P.sp p a b A x)) =
        v.B.P.sp p a b (s.m.bundle A) (s.m.g.sub x) := by
  have := P.spec (Set.mem_univ p)
  let G := Gear.map s.places
  have hr : G.warp.cut (A := fun _ => A) (A' := s.m.bundle A) (IsoA.refl _)
      (fun _ => x) (s.m.g.sub x) := by
    change (s.m.cmp ..).hom.push _ = _
    erw [AddMap.cmp_refl]
    exact Mor.aid_push _
  have e := (Gear.map_rigid s.places s.strong).total.sp p ab hr
  change (G.reduced ..).hom.push _ = _ at e
  rw [Gear.reduced_refl] at e
  exact e

private lemma Bed.amp_sp (d : Bed s b) (p : Nat.Primes) {l h} (lh : l ≤ h)
    (A : v.B.R.Bundle) (x : A.Cut) :
    (v.B.P.place p).rgt l h d.K A (v.B.P.sp p l h A x) =
        v.B.P.sp p l h (d.K.tensor A) ((tLeft d.K.gen).sub x) := by
  have := b.valid.fit.places.spec (Set.mem_univ p)
  let G := Gear.amp v.B.P d.K
  have hr : G.warp.cut (A := fun _ => A) (A' := d.K.tensor A) (IsoA.refl _)
      (fun _ => x) ((tLeft d.K.gen).sub x) := by
    change (d.K.tensorLeft.cmp ..).hom.push _ = _
    erw [Bundle.cmp_tensorLeft]
    exact Mor.aid_push _
  have e := (Gear.amp_rigid _ _ d.neutral (by rw [d.rank]; exact one_pos)).total.sp p lh hr
  change (G.reduced ..).hom.push _ = _ at e
  rw [Gear.reduced_refl] at e
  exact e

lemma Bed.chalk (d : Bed s b) (q : t.good) (x : D.F.Single) (X)
    {l h} (lh : l ≤ h) :
    d.lane.over.chalk q x X 0 l h =
      spot v.B.P s.m d.K b.T X 0 q l h (b.showAt.chalk q x X 0 l h) := by
  rw [Recital.chalk, d.lane.single]
  symm
  unfold spot Recital.chalk
  erw [move_sp s b.valid.fit.places q lh]
  exact d.amp_sp _ lh _ _

lemma Socket.Wired.side [FitKit] {p : Socket s b c} (w : p.Wired) :
    HarmonySide b c p.l.lane.over p.guest where
  generic x y X := by
    erw [p.l.lane.single, p.point, p.laws.product (single b x) (single c y)]
    rw [b.unit,c.unit,one_mul,one_mul]
  binary := w.binary
  wheel := by
    intro q x y α β hx hy hy' X l h lh
    erw [p.l.lane.joint,p.far,p.laws.local_product hx hy hy' _ lh]
    rw [b.unit,c.unit,one_mul,one_mul]
  switch := by
    intro q x y α β hx hy hy' X l h lh
    erw [p.l.chalk q x X lh,p.far,p.laws.local_product hx hy hy' _ lh]
    rw [b.unit,c.unit,one_mul,one_mul]

namespace Socket
variable [FitKit] (p : Socket s b c)

/-- See left via opposite guest. -/
lemma mirror {a} (y : D.F.pred a) (X) :
    p.l.lane.over.glyph y X 0 =
      ((p.zip.grid a).g X).pull (p.inv.guest.glyph y X 0) := by
  have k :
      (p.zip.grid a).g X ≫ₐ (p.inv.zip.grid a).g X = aid _ := by
    unfold Zipper.g
    erw [Bundle.map_seq_map,
      show ((p.zip.grid a).slot X).hom ≫ₐ ((p.inv.zip.grid a).slot X).hom = aid _
        from ((p.zip.grid a).slot X).hom_inv, Bundle.map_aid]
  erw [guest, Zipper.glyph_zero, ← Mor.seq_pull,k,Mor.aid_pull]
  rfl

lemma mirror_joint (q) (y : (D.wheel q).Single) (X l h) :
    p.l.lane.over.joint q y X 0 l h =
      (p.zip.r q X l h).pull (p.inv.guest.joint q y X 0 l h) := by
  have k : p.zip.r q X l h ≫ₐ p.inv.zip.r q X l h = aid _ := by
    unfold Zipper.r
    erw [← AF.map_seq,
      show (p.zip.slot X).hom ≫ₐ (p.inv.zip.slot X).hom = aid _
        from (p.zip.slot X).hom_inv, AF.map_aid]
  erw [guest, Zipper.joint_one, ← Mor.seq_pull, k, Mor.aid_pull]
  rfl

lemma chalk (q) (x : E.F.Single) (X l h) :
    p.guest.chalk q x X 0 l h =
      (p.zip.r q X l h).pull (p.r.lane.over.chalk q x X 0 l h) := by
  rw [Recital.chalk,guest,Zipper.glyph_one]
  exact p.zip.sp p.l.lane.valid.fit ..

lemma reverse (k : p.inv.Wired) :
    HarmonySide c b p.guest p.l.lane.over where
  generic x y X := by
    erw [guest, Zipper.glyph_zero, p.mirror y, ← Mor.pull_inf, Zipper.rk_g]
    exact k.side.generic x y X
  binary x y X := by
    erw [guest,Zipper.glyph_zero,p.mirror y, ← Mor.pull_inf, Zipper.rk_g]
    exact k.side.binary x y X
  wheel := by
    intro q x y α β hx hy hy' X l h lh
    erw [guest,Zipper.joint_one,p.mirror_joint q y, ← Mor.pull_inf, Zipper.len_r]
    exact k.side.wheel q x y hx hy hy' X lh
  switch := by
    intro q x y α β hx hy hy' X l h lh
    erw [p.chalk,p.mirror_joint q y, ← Mor.pull_inf, Zipper.len_r]
    exact k.side.switch q x y hx hy hy' X lh

lemma harmony [ETape.RankAPI] (w : p.Wired) (k : p.inv.Wired) (sp : E.Spokes) :
    Nonempty (Harmony s.m b c) :=
  ⟨{
    T := p.l.T
    left := p.l.lane.over
    right := p.guest
    valid := p.l.lane.valid
    unit := p.l.unit
    kept_left := p.l.kept
    kept_right := w.kept sp
    side := w.side
    flip := p.reverse k }⟩

end Socket
end OAI.NumberTheory.Langlands.GaloisReciprocity.Mixup

/-!
# Assembling Harmonics from slot laws
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Mixup
open ArithmeticIntersections Packet Arith Slot
open scoped Ac

variable {L : ℝ} {f : Fixture L} {v : Venue f} {t : Terrain} {D E : Desk t}
  {b : Broadcast v D} {c : Broadcast v E}

def arraySlot {R : Arith} {P : PrimePlaces R} (T : ETape P L) {a} (i : Idx a) :
    Hom T (T.array a) where
  tape w := (T.T w).objArrayMat (Mat.iota i)
  slot X w := (T.S X w).objArrayMat (Mat.iota i)
  ev _ _ _ := Cable.cross_col _ _ _ _
  radT _ _ _ _ _ := Cable.cross_col _ _ _ _
  radS _ _ _ _ _ := Cable.cross_col _ _ _ _

lemma undo {C : Ac} {X Y X' Y' : C} {i : IsoA X X'} {j : IsoA Y Y'}
    {f : Mor X Y} {g : Mor X' Y'}
    (e : i.hom ≫ₐ g = f ≫ₐ j.hom) :
    i.inv ≫ₐ f = g ≫ₐ j.inv := by
  calc
    _ = i.inv ≫ₐ f ≫ₐ (j.hom ≫ₐ j.inv) := by rw [j.hom_inv,Mor.seq_aid]
    _ = _ := by
      rw [← Mor.seq_assoc f, ← e, Mor.seq_assoc, ← Mor.seq_assoc, i.inv_hom,Mor.aid_seq]

structure Engine (v : Venue f) (t : Terrain) where
  sys : System t v.B.P v.B.P L
  laws : sys.Laws
  wide : t.L ≤ L

namespace Engine

variable (e : Engine v t)

def reverse : Engine v t where
  sys := {
    m := e.sys.m
    N := e.sys.N
    swap := fun h k => (e.sys.swap k h).symm }
  laws := {
    strong := e.laws.strong
    places := e.laws.places
    neutral := e.laws.neutral
    rank := e.laws.rank
    forward := fun h k => e.laws.backward k h
    backward := fun h k => e.laws.forward k h
    left := fun h h' f =>
      (e.laws.right h h' f).imp fun _ p _ k X => undo (p k X)
    right := fun h h' f =>
      (e.laws.left h h' f).imp fun _ p _ k X => undo (p k X) }
  wide := e.wide

def setup : Setup v t :=
  ⟨e.sys.m,e.laws.places,e.laws.strong,e.wide⟩

variable (b c)

def lane {A} (h : ETape.Valid A) :
    HomeLane e.setup.m (e.sys.N A) b.showAt :=
  Classical.choice (homeLane e.setup.places e.setup.strong (e.laws.neutral h)
    (by rw [e.laws.rank h]; exact h.mult_pos) b.valid b.laws)

def bed : Bed e.setup b where
  K := e.sys.N c.T
  neutral := e.laws.neutral c.valid
  rank := (e.laws.rank c.valid).trans c.unit
  lane := e.lane b c.valid

def both : Socket e.setup b c where
  l := e.bed b c
  r := e.bed c b
  sw := e.sys.swap b.valid c.valid
  laws := e.laws.forward b.valid c.valid
  flip := e.laws.backward b.valid c.valid

variable [FitKit]

lemma wired : (e.both b c).Wired := by
  intro a ha
  have hv := (FitKit.array _ _ c.valid a).valid (by
    rw [ETape.array_mult,c.unit,mul_one]
    exact_mod_cast Fintype.card_pos)
  let g := fun i : Idx a => (e.laws.right c.valid hv (arraySlot c.T i)).choose
  exact ⟨{
    K := e.sys.N (c.T.array a)
    neutral := e.laws.neutral hv
    rank := e.laws.rank hv
    lane := e.lane b hv
    sw := e.sys.swap b.valid hv
    laws := e.laws.forward b.valid hv
    g := g
    append := fun X i => (e.laws.right c.valid hv (arraySlot c.T i)).choose_spec b.valid X }⟩

lemma wiredInv : (e.both b c).inv.Wired :=
  e.reverse.wired c b

def harmonics [ETape.RankAPI] : Harmonics v t where
  m := e.setup.m
  places := e.setup.places
  strong := e.setup.strong
  harmony := fun b c _ => (e.both b c).harmony (e.wired b c) (e.wiredInv b c)
  mask := fun b => (e.wired b b).mask

end Engine

theorem harmonicsAPI [FitKit] [ETape.RankAPI] [SystemAPI] : HarmonicsAPI where
  exists_harmonics v t wide := by
    obtain ⟨sys,laws⟩ := SystemAPI.exists_system v.B t _ wide
      (v.anchor.imp fun _ h => h.valid)
    exact ⟨Engine.harmonics ⟨sys,laws,by linarith [t.L_pos]⟩⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Mixup
