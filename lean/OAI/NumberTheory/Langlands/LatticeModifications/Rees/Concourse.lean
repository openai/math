module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Mount
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Stand.Countertop
import OAI.NumberTheory.Langlands.RichNoNeg

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open _root_.CategoryTheory DG

namespace Panel
variable {X Y P Q : Type}
  [SmallCategory X] [SmallCategory Y] [SmallCategory P] [SmallCategory Q]
  (f : X ⥤ P) (g : P ⥤ Y ⥤ Q)

@[instance_reducible]
def duo : Rect X Y ⥤ Q := Pad.asPad _ g f

lemma row_duo (x : X) :
    Row x ⋙ duo f g = FullDom.inc (fun _ : Y => True) ⋙ g.obj (f.obj x) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b u
  exact (Pad.asPad_row g f (s := x) (d := fun _ _ => True)
    (x := a.val) (y := b.val) trivial trivial u).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

lemma col_duo (y : Y) :
    Col y ⋙ duo f g = FullDom.inc (fun _ : X => True) ⋙ f ⋙ g.flip.obj y := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b u
  exact (Pad.asPad_col g f (x := y) (d := fun _ _ => True)
    (s := a.val) (t := b.val) trivial trivial u).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

variable [Preadditive X] [Preadditive Y]
  {K L : Shape} (r : Curtain X K) (s : Curtain Y L) {D : DGCat.{0}}
  (h : Q ⥤ D.Obj)

omit [Preadditive X] in
lemma across (x : X) (F : Diag L D)
    (e : Nonempty ((s.view D).obj F ≅ g.obj (f.obj x) ⋙ h)) :
    Nonempty ((s.on _ D).obj F ≅ Row x ⋙ duo f g ⋙ h) := by
  rw [← Functor.assoc, row_duo, Functor.assoc]
  exact e.map (Functor.isoWhiskerLeft _)

omit [Preadditive Y] in
lemma down (y : Y) (F : Diag K D)
    (e : Nonempty ((r.view D).obj F ≅ f ⋙ g.flip.obj y ⋙ h)) :
    Nonempty ((r.on _ D).obj F ≅ Col y ⋙ duo f g ⋙ h) := by
  rw [← Functor.assoc, col_duo, Functor.assoc, Functor.assoc]
  exact e.map (Functor.isoWhiskerLeft _)

end Panel


open Peak PIT Supply Lab Wall
variable {r : Roster} {S : Wall.Shape r}
  {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}
  {p : Duo x y v} {a : v.Bids}

theorem Deck.Good.lifts [RoofLaw] {d : Deck x} (k : d.Good) :
    ∃ F, ((Probe.spec ℚ d.d).curtain.view x.test.T).obj F = d.f ⋙ x.test.gen := by
  let := k.add
  let F : Enh (cpx d.Line) x.test.T := x.test.q.comp (cpx.map d.f).enh
  have e (q i) {h : ℚ} (hh : 0 ≤ h) :
      Limits.IsZero (F.ob (Cube.tot (Probe.koszul d.d q i hh))) := by
    change Limits.IsZero (x.test.q.ob ((cpx.map d.f).obj (Cube.tot (Probe.koszul d.d q i hh))))
    rw [Cube.map_tot]
    exact x.test.null_iff.mp (k.null q i h hh)
  refine ⟨Probe.ofKS F (fun q i _ => e q i), ?_⟩
  change Probe.lines _ = _
  rw [Probe.lines_ofKS]
  unfold F
  rw [DGCat.Obj.comp_h,Strict.enh_h,← Functor.assoc,cpx.ι_map]
  rfl

namespace Stand
open Kiosk

variable (d : Stand p a)

@[instance_reducible]
def feed : (i : Peak.Side) →
    (passive x y i).edict.Packet ⥤ (active x y i).edict.Packet ⥤ (v.edict a).Packet
  | .X => d.bin.flip
  | .Y => d.bin

@[instance_reducible]
def rowJob (b : x.edict.Packet) :=
  (Peak.Duo.cap_fits d.links d.slots d.j b).front

@[instance_reducible]
def job : (i : Peak.Side) → (passive x y i).edict.Packet →
    Enh (active x y i).test.T (v.test a).T
  | .X => d.swap.rowJob
  | .Y => d.rowJob

variable [Test.PushLaw]

lemma row_done (b : x.edict.Packet) :
    Nonempty (y.test.gen ⋙ (d.rowJob b).h ≅ d.bin.obj b ⋙ (v.test a).gen) :=
  (Peak.Duo.cap_fits d.links d.slots d.j b).front_gen

lemma col_done (b : y.edict.Packet) :
    Nonempty (x.test.gen ⋙ (d.swap.rowJob b).h ≅ d.bin.flip.obj b ⋙ (v.test a).gen) := by
  rw [bin_flip]
  obtain ⟨u⟩ := d.swap.row_done b
  rw [bin_obj] at u
  exact ⟨u ≪≫ Functor.isoWhiskerRight (d.colTurn b).symm _⟩

lemma done (i b) :
    Nonempty ((active x y i).test.gen ⋙ (d.job i b).h ≅
      (d.feed i).obj b ⋙ (v.test a).gen) := by
  cases i
  · exact d.col_done _
  · exact d.row_done _


lemma flipped (i b) :
    ∃ F : Enh (passive x y i).test.T (v.test a).T,
      Nonempty ((passive x y i).test.gen ⋙ F.h ≅
        (d.feed i).flip.obj b ⋙ (v.test a).gen) := by
  cases i
  · exact ⟨_,d.row_done b⟩
  · exact ⟨_,d.col_done b⟩

variable {i : Peak.Side} (l : Deck (passive x y i))

@[instance_reducible]
def piste := Panel.duo l.f (d.feed i)

@[instance_reducible]
def trail := d.piste l ⋙ (v.test a).gen

lemma east (t) :
    Nonempty ((((active x y i).test.curtain).on _ (v.test a).T).obj
      (d.job i (l.f.obj t)) ≅ Panel.Row t ⋙ d.trail l) := by
  apply Panel.across
  rw [Test.curtain_view_obj]
  exact d.done _ _

lemma south [RoofLaw] (k : l.Good) (b) :
    (Probe.spec ℚ l.d).curtain.Possible _ (Panel.Col b ⋙ d.trail l) := by
  obtain ⟨F,h⟩ := k.lifts
  obtain ⟨G,⟨j⟩⟩ := d.flipped i b
  refine ⟨G.comp F, Panel.down _ _ _ _ _ _ ?_⟩
  rw [Curtain.view_comp, h, Functor.assoc]
  exact ⟨Functor.isoWhiskerLeft _ j⟩


variable (w : Kiosk B) (c : ℚ) {D : DGCat.{0}}
  (G : Enh (cpx w.Seed) ((v.test a).Rep D))

def Run (H : (w.rack x y c i l).Pack D) :=
  ∀ t, Nonempty ((w.rack x y c i l).corridor H ((Probe.spec ℚ l.d).curtain.vertex t) ≅
    G.h ⋙ ((d.job i (l.f.obj t)).pre D).h)

theorem run [RoofLaw] (k : l.Good)
    (valid : (w.rack x y c i l).Valid)
    (rich : ∃ n, (v.test a).Rich n) :
    ∃ H, Nonempty (((w.rack x y c i l).glance D).obj H ≅
       (w.rack x y c i l).board G (d.trail l)) ∧ d.Run l w c G H := by
  obtain ⟨n,r⟩ := rich
  have q : Quiet (d.trail l) (d.trail l) :=
    fun t u => r.noNeg ((d.piste l).obj t) ((d.piste l).obj u)
  obtain ⟨H,h,g⟩ := Rack.mounted G valid q (fun t => ⟨_, d.east l t⟩) (d.south l k)
  exact ⟨H,h, fun t => g _ _ (d.east l t)⟩


omit [Test.PushLaw] in
lemma piste_y {l : Deck (passive x y .Y)} {t u : Rect l.Line y.edict.Packet}
    (f : t ⟶ u) :
    (d.piste l).map f =
      (d.col t.x).map (l.f.map f.s) ≫ (d.row (l.f.obj u.s)).map f.x := rfl

omit [Test.PushLaw] in
lemma piste_x {l : Deck (passive x y .X)} {t u : Rect l.Line x.edict.Packet}
    (f : t ⟶ u) :
    (d.piste l).map f =
      (d.col (l.f.obj t.s)).map f.x ≫ (d.row u.x).map (l.f.map f.s) :=
  (d.interchange f.x (l.f.map f.s)).symm

end Stand
end OAI.NumberTheory.Langlands.LatticeModifications.Rees
