module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Bracket
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Yard
public import OAI.NumberTheory.Langlands.Curtain
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Rack
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Settles
public import OAI.NumberTheory.Langlands.Probe.Shape

/-!
# Two-slot requests and ATP packing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open Peak PIT Supply Lab Wall
variable {r : Roster} {S : Shape r}
  {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}

open _root_.CategoryTheory DG Shuttle

/-- Low choices at a two-slot Actual station, with an X grove supply
and a single Y satellite grain. Compatible with testing only on
a restricted supply of X seeds. -/
structure Kiosk (B : Machine I) where
  left : Stamp B
  right : Stamp B
  hedge : Hedge B
  viewer : Viewer B
  pred : Grain B.N → Prop
  satellite : Grain B.N
  mask : ∀ i, B.Mask i

namespace Kiosk
variable (w : Kiosk B) (x y : Pod S B)

abbrev Seed := Yard w.hedge.st.U w.viewer w.hedge.region w.pred

/-- Canonical packing within X. -/
def wx (s : w.Seed) (a : x.edict.Packet) : Sheet B.N x.P.Yaw :=
  w.left.sheet _ * s.grain.sheet 0 * a.val

def wy (b : y.edict.Packet) : Sheet B.N y.P.Yaw :=
  w.right.sheet _ * w.satellite.sheet 0 * b.val

def lot (s : w.Seed) (a : x.edict.Packet) (b : y.edict.Packet) : Bracket x y where
  left := (w.wx x s a).tag
  right := (w.wy y b).tag
  box := (w.wx x s a).box.mul (w.wy y b).box

variable {w x y}

/-- Representatives: Hedge arrow is an actual raw-year operation. -/
def Represents {s t : w.Seed} (σ : w.hedge.Arrow s.grain t.grain) (u : s ⟶ t) :=
  ∀ᶠ i in w.hedge.st.U.f, (Yard.year u i).arr =
    (w.viewer.lamp i).eye.map (σ.shoot.val i).arr


def product (x y : Pod S B)
    {s t : w.Seed} (σ : w.hedge.Arrow s.grain t.grain)
    (a a' : x.edict.Packet) (b b' : y.edict.Packet)
    (f : MX B a.val.box a'.val.box) (g : MX B b.val.box b'.val.box) :
    Lots (w.lot x y s a b) (w.lot x y t a' b') :=
  let seed := (σ.shoot.mx.wl w.left.batch).wr a.val.box
  let mx := seed.seq (f.wl (w.left.batch.mul t.grain.box))
  let my := g.wl (w.right.batch.mul w.satellite.box)
  ((mx.wr (w.wy y b).box).seq (my.wl (w.wx x t a').box)).tape w.mask

def Presents (x y : Pod S B)
    {s t : w.Seed} {a a' : x.edict.Packet} {b b' : y.edict.Packet}
    (u : s ⟶ t) (φ : a ⟶ a') (ψ : b ⟶ b')
    (m : Lots (w.lot x y s a b) (w.lot x y t a' b')) :=
  (u = 0 ∧ ∀ i, m i = 0) ∨
  ∃ σ f g, Represents σ u ∧
    x.edict.program.Go false a.val a'.val f ∧ x.edict.program.arrow a a' f = φ ∧
    y.edict.program.Go false b.val b'.val g ∧ y.edict.program.arrow b b' g = ψ ∧
    product x y σ a a' b b' f g = m

def active (x y : Pod S B) : Peak.Side → Pod S B
  | .X => x
  | .Y => y

def passive (x y : Pod S B) : Peak.Side → Pod S B := active y x


def cx (w : Kiosk B) (x : Pod S B) (c : ℚ) (s : w.Seed) (a : x.edict.Packet) :=
  Margin x c (w.wx x s a).tag

def cy (w : Kiosk B) (y : Pod S B) (c : ℚ) (_ : w.Seed) (b : y.edict.Packet) :=
  Margin y c (w.wy y b).tag

def positive (w : Kiosk B) (x y : Pod S B) (c : ℚ) :
    (i : Peak.Side) → w.Seed → (active x y i).edict.Packet → Prop
  | .X => w.cx x c
  | .Y => w.cy y c

def other (w : Kiosk B) (x y : Pod S B) (c : ℚ) :
    (i : Peak.Side) → w.Seed → (passive x y i).edict.Packet → Prop
  | .X => w.cy y c
  | .Y => w.cx x c

end Kiosk

open Kiosk

/-- Static pencil request. -/
structure Deck (x : Pod S B) where
  σ : Type
  d : σ → ℕ
  f : Probe.Line ℚ d ⥤ x.edict.Packet

namespace Deck
variable (d : Deck x)
abbrev Line := Probe.Line ℚ d.d

structure Good : Prop where
  add : d.f.Additive
  null (q) (i) (h : ℚ) (hh : 0 ≤ h) :
    x.test.null (Cube.tot (Probe.koszul d.d q i hh ⋙ d.f))
  finite : Finite d.σ
  yaw (a) : (d.f.obj a).val.tag.yaw = 0
  wide (r : ℚ) : ∃ z, ∀ a : d.Line, z ≤ a.level →
    r • x.F.extend x.H ≤ (d.f.obj a).val.tag.width


/-- A static question at passive width z along H. -/
def One (a : d.Line) (z : ℚ) :=
  x.test.rank (d.f.obj a) = 1 ∧
    (d.f.obj a).val.tag.width = z • x.F.extend x.H

end Deck

namespace Kiosk

/-- The margin c is typically (C+1)h for aperture window h. -/
@[instance_reducible]
def rack (w : Kiosk B) (x y : Pod S B) (c : ℚ)
    (i : Peak.Side) (d : Deck (passive x y i)) : Rack w.Seed where
  x :=
    { X := d.Line
      K := Probe.shape ℚ d.d
      curtain := (Probe.spec ℚ d.d).curtain
      d := fun s a => w.other x y c i s (d.f.obj a) }
  y :=
    { X := (active x y i).edict.Packet
      K := (active x y i).test.T.bar
      curtain := (active x y i).test.curtain
      d := w.positive x y c i }

variable {w : Kiosk B} {c : ℚ} {i : Peak.Side} {d : Deck (passive x y i)}

def packet : (w.rack x y c i d).trip → Bracket x y :=
  match i with
  | .X => fun a => w.lot x y a.s.s a.x (d.f.obj a.s.x)
  | .Y => fun a => w.lot x y a.s.s (d.f.obj a.s.x) a.x

def Witness : (a b : (w.rack x y c i d).trip) →
    (a ⟶ b) → Lots (packet a) (packet b) → Prop :=
  match i with
  | .X => fun _ _ f => Presents x y f.s.s f.x (d.f.map f.s.x)
  | .Y => fun _ _ f => Presents x y f.s.s (d.f.map f.s.x) f.x

end Kiosk


namespace Kiosk
variable {H : Heart} {K : Type}

/-- Agreement through a Bourse Track, tested only on canonical Brackets
on chosen witnesses (can vary freely per source and arrow). -/
structure Receipt (w : Kiosk B) (A : Mint H)
    (V : Track (Lots (x := x) (y := y)) H.C)
    {c : ℚ} {i : Peak.Side} {d : Deck (passive x y i)}
    (chosen : (a b : (w.rack x y c i d).trip) →
      (a ⟶ b) → Lots (packet a) (packet b) → Prop)
    (g : (w.rack x y c i d).trip ⥤ A.metal.C.Obj) where
  iso (a) : g.obj a ≅ A.up.obj (V.obj (packet a))
  square (a b) (f) (m) : chosen a b f m →
    g.map f ≫ (iso b).hom = (iso a).hom ≫ A.up.map (V.map m)

/-- Input interface: the static-positive part of a source (a diagram in
paid active representations) and receipts from the Bourse base track. -/
structure Source (w : Kiosk B) (A : Mint H)
    (V : Track (Lots (x := x) (y := y)) H.C)
    (c : ℚ) (i : Peak.Side) (d : Deck (passive x y i)) where
  pref : Pad (w.rack x y c i d).x.d ⥤
    Diag (active x y i).test.T.bar A.metal.C
  multi : Trip.Multi (((w.rack x y c i d).reify A.metal.C).obj pref)
  chosen (a b : (w.rack x y c i d).trip) (u : a ⟶ b) (m : Lots (packet a) (packet b)) : Prop
  hits (a b u) : ∃ m, chosen a b u m
  witness (a b u m) : chosen a b u m → Witness a b u m
  receipt : w.Receipt A V chosen (((w.rack x y c i d).reify A.metal.C).obj pref)

variable {w : Kiosk B} {c : ℚ} {i : Peak.Side} {d : Deck (passive x y i)}

/-- Source earnings needed by Rees. -/
def Pays {A} (b : Bourse x y H K) (s : w.Source A b.base c i d) :=
  ∀ a f u m, s.chosen a f u m →
    b.pays (packet a) (packet f) m

/-- Output ATP pack: delta at a specified aperture with all beta arrows.
(The agreements do not involve any peak or BUP coefficients.) -/
structure Oxygen (A : Mint H) (b : Bourse x y H K) (j : ℚ)
    (s : w.Source A b.base c i d) where
  pack : (w.rack x y c i d).Pack A.metal.C
  beta (k : K) : s.pref ⟶ ((w.rack x y c i d).x.glance _).obj pack
  receipt : w.Receipt A (b.delta j) s.chosen (((w.rack x y c i d).glance A.metal.C).obj pack)
  agrees (k : K) (a) :
    (((w.rack x y c i d).reify A.metal.C).map (beta k)).app a ≫ (receipt.iso a).hom =
      (s.receipt.iso a).hom ≫ A.up.map (b.beta j k (packet a))

/-- Award at the active side. -/
def branch (q : Award x y) : (i : Peak.Side) → (active x y i).Branch
  | .X => q.left
  | .Y => q.right

/-- Pack at passive line a, enhanced evaluation on every seed complex. -/
def sectionAt (D : DGCat.{0})
    (r : (w.rack x y c i d).Pack D) (a : d.Line) :
    Enh (cpx w.Seed) ((active x y i).test.Rep D) :=
  (vert _ ((w.rack x y c i d).x.curtain.vertex a)).enh.comp r


/-- A score is used simultaneously for all static assessments.
The static contribution z *plus satellite*, even when
the satellite is in the active slot. -/
def Graded (N : Metal) (j : ℚ) (r : (w.rack x y c i d).Pack N.C)
    (q : Award x y) (sat : ℚ) (inp : ℂ → Fare)
    (X : Diag DG.seq (cpx w.Seed)) (s : Score) : Prop :=
  ∀ a z, d.One a z →
    (branch q i).Assessed (active x y i).H N q.K inp s i j (z + (sat : ℝ))
      (q.amount * (j:ℝ)^q.K.d) ((sectionAt N.C r a).comp X)

variable (w)

/-- Public conclusion schema 1: ATP pack exists, all witnesses also
earn full Peak Passage (additional conclusion not specified here). -/
def Available (C : ℚ) (A : Mint H) (b : Bourse x y H K) :=
  ∀ h, 0 < h → ∀ i d, d.Good →
   let c := (C+1)*h
   (w.rack x y c i d).Valid ∧
    (∀ j : Window h, ∀ s : w.Source A b.base c i d, Pays b s →
      Nonempty (Oxygen A b j s))

/-- Public conclusion schema 2: for any assessed input, a common score
applies to *every* ATP pack at paid lanes, including those chosen in advance. -/
def Paid (C : ℚ) (A : Mint H) (b : Bourse x y H K)
    (q : Award x y) (sat : ℚ) (inp : ℂ → Fare)
    (X : Diag DG.seq (cpx w.Seed)) : Prop :=
  ∃ score : Score, score.OK q.K inp q.η ∧
    ∀ h i d, d.Good →
      let c := (C+1)*h
      ∀ j : Window h, ∀ s : w.Source A b.base c i d, Pays b s →
        ∀ u : Oxygen A b j s, Graded A.metal j u.pack q sat inp X score

end Kiosk

end OAI.NumberTheory.Langlands.LatticeModifications.Rees
