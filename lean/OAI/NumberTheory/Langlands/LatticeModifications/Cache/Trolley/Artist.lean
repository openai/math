module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stroke

/-!
# A single vertex
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley
open _root_.CategoryTheory Filter DG Emission Cuisine Supply PIT Freight
open scoped Ac
open Stand

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {F G : Face} {m : S.Records} {h : Perch x U F G m}
variable {M : Type} [GeneralizedBooleanAlgebra M] {t : Trolley h M}
variable {H : Heart} {Z : DGCat.{0}} {s : Scanner Z} {B : Bandstand s H}

def Backing.voucher (b : Backing t) : t.Voucher t.hull := Classical.choice b.ticket

abbrev rawS (t : Trolley h M) (v : h.seed) (p : h.tX.Packet) :=
  (t.hull.SAt p).eval (h.run.obj v)

abbrev rawT (t : Trolley h M) (v : h.seed) (q : h.tY.Packet) :=
  (t.hull.T q).eval (h.run.obj v)

/-- One-sided dynamic inputs and station backing, on Y for S or X for T. -/
structure ArtistS (t : Trolley h M) {θ : h.Y ⟶ Z} {a : Flute h.ey U G m s.high H}
    (_ : Tour B θ a) : Prop extends t.Backing where
  high : ∀ᶠ i in s.high, t.HotY (a.tick i)

structure ArtistT (t : Trolley h M) {θ : h.X ⟶ Z} {a : Flute h.ex U F m s.high H}
    (_ : Tour B θ a) : Prop extends t.Backing where
  high v : ∀ᶠ i in s.high, t.HotX v (a.tick i)


open Bandstand

namespace ArtistT

variable {θ : h.X ⟶ Z} {a : Flute h.ex U F m s.high H} {A : Tour B θ a}
variable (b : t.ArtistT A) {q : h.tY.Packet}

def port (v : h.seed) (hq : t.HotY q) : Tour.Port a (t.pierX a v q) (t.rawT v q) :=
  ⟨(b.voucher.X v q hq).here,(b.voucher.X v q hq).iso⟩

def line v (hq : t.HotY q) :
    B.Line (θ.h.obj (t.rawT v q).src) (a.tube.rate (t.pierX a v q).v) :=
  (b.port v hq).line A

attribute [local irreducible] DGCat.instCategoryObj

lemma played v (hq : t.HotY q) :
    (b.port v hq).Played A t.Ω (fun i => t.pays v (a.tick i) q) := by
  refine Tour.Port.played A _ b.complete ?_
  filter_upwards [b.high v] with i hi
  obtain ⟨_,d⟩ := b.funds _ _ _ hi hq
  exact (b.port v hq).honor A (r₀ := t.recipe) (ℓ := t.label v (a.tick i) q)
    ((b.voucher.X v q hq).earns _ hi) d

lemma wire {v w : h.seed} (hq : t.HotY q) (e : h.Edge v w) :
    (b.line v hq).Matches (b.line w hq)
      (θ.h.map ((t.hull.T q).src.h.map (h.runEdge e)))
      (a.tube.stroke (haul (t.wy q) e.shoot)) := by
  obtain ⟨r,eq,m⟩ := b.voucher.moveX hq e
  rw [← eq]
  exact Tour.Port.match_stroke A b.tracksX (b.port v hq) (b.port w hq) _ r m

end ArtistT


namespace ArtistS

variable {θ : h.Y ⟶ Z} {a : Flute h.ey U G m s.high H} {A : Tour B θ a}
variable (b : t.ArtistS A) {v w : h.seed} {p p' : h.tX.Packet}

def port (hv : t.HotX v p) : Tour.Port a (t.pierY a v p) (t.rawS v p) :=
  ⟨(b.voucher.Y v p hv).here,(b.voucher.Y v p hv).iso⟩

def line (hv : t.HotX v p) :
    B.Line (θ.h.obj (t.rawS v p).src) (a.tube.rate (t.pierY a v p).v) :=
  (b.port hv).line A

attribute [local irreducible] DGCat.instCategoryObj

lemma played (hv : t.HotX v p) :
    (b.port hv).Played A t.Ω (fun i => t.pays v p (a.tick i)) := by
  refine Tour.Port.played A _ b.complete ?_
  filter_upwards [b.high] with i hi
  obtain ⟨_,d⟩ := b.funds _ _ _ hv hi
  exact (b.port hv).honor A (r₀ := t.recipe) (ℓ := t.label v p (a.tick i))
    ((b.voucher.Y v p hv).earns _ hi) d

lemma match_cross (hv : t.HotX v p) (hw : t.HotX w p')
    (e : h.Edge v w) (f : h.Step p p') :
    (b.line hv).Matches (b.line hw)
      (θ.h.map (t.hull.cross e f.arrow))
      (a.tube.stroke (toll (h.drive e p p' f.f) t.sat)) := by
  obtain ⟨r,eq,m⟩ := b.voucher.moveY hv hw e f.go
  rw [← eq]
  exact Tour.Port.match_stroke A b.tracksY (b.port hv) (b.port hw) _ r m


variable {i j : h.net.Obj}

set_option backward.isDefEq.respectTransparency.types false in
lemma spur (hv : t.HotX (h.node i) p) (hw : t.HotX (h.node j) p)
    (e : h.net.edge i j) :
    (b.line hv).Matches (b.line hw)
      (θ.h.map ((t.hull.SAt p).src.h.map (h.rawGen.map e)))
      (a.tube.stroke (t.spur p e)) := by
  have g := b.match_cross hv hw e ⟨_,.id _⟩
  rw [Perch.Step.arrow,b.id p,Perch.Hull.cross,
    h.tX.gen.map_id,CategoryTheory.Functor.map_id] at g
  exact Eq.mpr (congrArg
    (fun f : (t.rawS (h.node i) p).src ⟶ (t.rawS (h.node j) p).src =>
      (b.line hv).Matches (b.line hw) (θ.h.map f) (a.tube.stroke (t.spur p e)))
    (Category.comp_id _).symm) g

lemma heel (hv : t.HotX (h.node i) p) (hw : t.HotX (h.node i) p')
    (f : h.Step p p') :
    (b.line hv).Matches (b.line hw)
      (θ.h.map ((t.hull.S.src.ob (h.run.obj (h.node i))).h.map (h.tX.gen.map f.arrow)))
      (a.tube.stroke (t.heel i f)) := by
  obtain ⟨e,id,w,_⟩ := b.peg i
  have g := b.match_cross hv hw e f
  change h.runEdge (v := h.node i) (w := h.node i) e = 𝟙 _ at w
  erw [Perch.Hull.cross,w,CategoryTheory.Functor.map_id,Category.id_comp] at g
  unfold Trolley.heel Perch.pedal
  erw [← id]
  exact g

end ArtistS

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley
