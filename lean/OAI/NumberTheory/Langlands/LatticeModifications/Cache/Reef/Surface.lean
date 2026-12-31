module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Mirror
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Reflection
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Optic
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Polar
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryNoon
public import OAI.NumberTheory.Langlands.LatticeModifications.Eden
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.RF
public import OAI.NumberTheory.Langlands.Marquee
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.CipherClip
import OAI.NumberTheory.Langlands.LatticeModifications.Certify
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.QuotesUtil

/-!
# Mirror construction

Use the column lights of the canonical window, on columns with pencil and
frame calibrated to the roll on that window. They satisfy the polar
conditions, giving packed radar. By fenestration and sparse drawing
(Reflection), the packed lamp draws the flat window through the comparison
at *clips*. Thus the sparse lamp square gives comparison at all objects;
the pointwise calibration of Reflection is retained.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open _root_.CategoryTheory DG Supply PIT Emission Cuisine Stand _root_.Filter Probe Lab

set_option autoImplicit false

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I}
variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
variable {π : (W.bind Z).Reindex U}
variable {F : Face} {m : S.Records}

-- Many uses of definitional through-retake identifications.
set_option backward.isDefEq.lazyProjDelta false

namespace Surface

section Column
variable {k : F → ℕ}
variable {M : Machine I} (B : Playbill M Idle F)

abbrev lot := (B.scene F.cone).sec .direct
abbrev stage (r : Ruler M Idle (Line ℚ k)) :=
  (Abacus.mk B.stamp r).roll B

/-- Specifications of each column lamp (also that of flat). -/
structure View (r : Ruler M Idle (Line ℚ k)) (Y : Mint B.reader.heart)
    (J : Light (lot B).C Y.metal k) where
  accepts : r.Accepts B.edict
  label t : B.test.label (r.packet _ accepts (bundle k t)) = t
  draw : Optic.Draw B.studio F.cone Y
  frame : Light.Frame J ((stage B r).post Y.up) ((B.scene F.cone).gen .direct)
  optic (t) : Light.trace J t ≅
    (B.studio.look Y F.cone .direct).h ⋙ (B.test.atPacket _ (r.packet _ accepts t)).h
  film (v t g) : (frame.iso v t g).hom =
    (optic t).hom.app _ ≫ ((draw.vertex v).iso (r.packet _ accepts t) g).hom
  glows {z} : z ∈ F.cone.tube → Light.Glows J ((lot B).P.price z) z 1

abbrev Column := View (k := k) (bill x U F m)

variable [CanvasLaw] [CastLaw]

omit [Serre.Available] in
lemma column {r : Ruler M Idle (Line ℚ k)} {b}
    (c : r.Calibrated B.edict (F.window F))
    (p : B.Production F.cone b)
    {Y : Mint B.reader.heart} (g : Y.Good 1) :
    ∃ J, Nonempty (View B r Y J) := by
  have a := (Optic.draw B.studio F.cone Y p.valid g).some
  refine ⟨Optic.lamp B.studio F.cone Y c.pencil, c.accepts, fun t => (c.label t).trans ?_,
    a, Optic.frame B F.cone Y c a p.toStocked.cast,
    Optic.trace B.studio F.cone Y c.pencil, fun _ _ _ => rfl, ?_⟩
  · unfold Stencil.label
    rw [F.window_mat,F.extendTo_self]
    exact zero_add t
  · intro z hz
    have e : (F.window F).route z = z := by rw [F.window_route,F.route_self]; rfl
    have h := p.valid.shines .direct g c.pencil hz (e.symm ▸ hz)
    rw [e] at h
    exact h

end Column

variable {p : x.Buttons} {s : ℕ → ℕ}
  (h : x.Choir π p s F m)
  (q : Tracer x π m) (d : Ink x π m)

local notation "old" => venue x U F m
local notation "B" => x.repeatBook π F m Seal.Mode.direct
local notation "V" => fun i => venue (yr x π i) (Z i) F (mr π m i)
local notation "k" => F.degrees s
local notation "standard" => x.anchor p s F m

set_option backward.isDefEq.respectTransparency.types false in
/-- Choose all the data before determining the packed-frame comparison. -/
structure Team (h : x.Choir π p s F m) (q : Tracer x π m) (d : Ink x π m) where
  J : Light (old).C (inked q d).metal k
  main : Column (standard).ruler (inked q d) J
  j (i) : Light (V i).C (d.row i).metal k
  large : ∀ᶠ i in W.f, Nonempty (Column (x := yr x π i)
    ((standard).retake (π.piece i)).ruler (d.row i) (j i))
  polar : Polar W V j (F.light s)
  shows {z} : z ∈ F.cone.tube →
    (dive x π F m).Shows ((old).P.price z) ((B).book.P.price z) 1
  riv : River x π F m
  safe : (sea x π F m).Afloat
  ready : (x.scene U F m).Ready
  resolves : (gen x U F m).Resolves (flap x π F m)
  high : ((standard).roll (bill x U F m)).High

lemma choose_team [Forge.DialLaw] [Bare.Hand] [ZenithLaw] [EdenLaw] [CastLaw] [CanvasLaw]
    [Test.RFLaw] [PackLaw] [PileLaw] : Nonempty (Team h q d) := by
  let := h.ci
  have flat := h.full.choose_spec.anchor
  have prod := (ZenithLaw.polished h.full.choose_spec).toProduction
  have g : (inked q d).Good 1 := d.piled.pull_one q.scales
  obtain ⟨J,⟨main⟩⟩ := column _ flat.calibrated prod g
  let j (i) := Classical.epsilon fun l : Light (V i).C (d.row i).metal k =>
    Nonempty (Column (x := yr x π i) ((standard).retake (π.piece i)).ruler (d.row i) l)
  have large : ∀ᶠ i in W.f, Nonempty
      (Column (x := yr x π i) ((standard).retake (π.piece i)).ruler (d.row i) (j i)) := by
    filter_upwards [h.rows,h.anchorRows] with i u c
    exact Classical.epsilon_spec (column _ c.calibrated
      (ZenithLaw.polished u.choose_spec).toProduction (d.good i))
  have stock : (B).Stock (F.light s) := Catalog.family_stock
    (h.rows.mono fun _ u => (ZenithLaw.polished u.choose_spec).toProduction.valid.bench .direct)
  have polar : Polar W V j (F.light s) :=
    ⟨fun i => (d.good i).metal, stock, fun hz => large.mono fun _ u => u.some.glows hz⟩
  have recd := h.recorded q .direct
  obtain ⟨riv⟩ := recd.sampled.issues.inlet (recd.valid.total _)
  refine ⟨J, main, j, large, polar, ?_, riv, ⟨stock.inPrint.valid,stock.inPrint.thin⟩,
    prod.valid.ready, (h.refuge .direct).resolves,
    flat.high prod.toStocked F.window_enters⟩
  intro z hz
  exact (recd.sampled.quotes (subset_closure hz)).shows
    (prod.valid.bench .direct) stock.inPrint.bench hz hz

namespace Team

variable {h q d} (t : Team h q d)

abbrev ok (i) := Nonempty
    (Column (x := yr x π i) ((standard).retake (π.piece i)).ruler (d.row i) (t.j i))

def aux (i) (u : t.ok i) := u.some
abbrev tick := (standard).ruler.packet _ t.main.accepts

theorem lasts v i (u : t.ok i) : Lasts π (t.tick v) i :=
  (t.aux i u).accepts v

abbrev pack := Polar.float W V t.j

variable (q d) in
abbrev roll := (((standard).roll (bill x U F m)).pre (flap x π F m)).post (inked q d).up

abbrev Frame := Light.Frame t.pack (roll (p := p) (s := s) (F := F) q d) (pel x π F m)
abbrev oldFrame := Roll.Frame.pre t.main.frame (flap x π F m)

abbrev Square (y : t.Frame) :=
  LampSquare (A := x.scene U F m) (F := dive x π F m)
    (J := t.J) (K := t.pack) (Iso.refl (pel x π F m)) t.oldFrame y

lemma square [CanvasLaw] [PackLaw] (y : t.Frame) : Nonempty (t.Square y) := by
  exact t.ready.sparseSquare_of_glows (F := dive x π F m)
    (J := t.J) (K := t.pack)
    (R := roll (p := p) (s := s) (F := F) q d)
    d.piled.metal t.resolves (.refl _)
    ⟨fun v => t.high ((flap x π F m).obj v),
      fun _ => ((inked q d).lift _).2⟩
    t.oldFrame y fun z hz =>
      ⟨z,t.main.glows hz,(t.polar.glowsPack hz).comp (t.shows hz)⟩

def peer {y : t.Frame} (b : t.Square y) (v) :=
  b.line v ≪≫ t.main.optic v

lemma stamped {y : t.Frame} (b : t.Square y) (u : (cgraph x π F m).Obj) (v)
    (g : (bill x U F m).roll.live ((flap x π F m).obj u) (t.tick v)) :
    (t.peer b v).hom.app _ ≫ (take t.main.draw _ _ g).hom =
      (y.iso u v g).hom := by
  refine (Category.assoc ..).trans ?_
  refine (congrArg (_ ≫ ·) (t.main.film _ _ g).symm).trans ?_
  refine (b.line_sq u v g).trans ?_
  exact ((congrArg (· ≫ _) ((Light.trace t.pack v).map_id _))).trans (Category.id_comp _)

lemma mirror [CanvasLaw] [PackLaw] [Forge.DialLaw] [Bare.Hand] [ScannerLaw]
    (t : Team h q d) :
    Nonempty (Mirror F q d) := by
  let w := h.panes q h.full.choose_spec.anchor
  obtain ⟨y,hy⟩ := Reflection.reflect (s := d) (J := t.pack) (j := t.j)
    w t.riv t.polar.fleet (fun i u => (t.aux i u).frame) t.large t.polar.radar.tank
  obtain ⟨b⟩ := t.square y
  refine ⟨t.safe, ⟨_,t.polar.stock⟩, t.shows, t.riv, t.polar.radar,
    fun v => t.tick (bundle k v), t.main.label, t.main.draw, fun v => t.peer b (bundle k v),
    t.ok, t.large, fun v => t.lasts (bundle k v),
    fun i u => (t.aux i u).draw, fun v i u => (t.aux i u).optic (bundle k v), ?_⟩
  intro u v g
  refine ⟨h.full.glow h.full.choose_spec.anchor ((flap x π F m).obj u) (bundle k v) g, ?_⟩
  erw [t.stamped b u _ g]
  obtain ⟨haul,seen⟩ := hy u (bundle k v) g
  refine ⟨haul,(w.lit u _ g).mono fun i l z a => ?_⟩
  have k' := (w.window i).live a l
  refine ⟨k', (seen i z l a).trans ?_⟩
  refine Eq.trans ?_ ((t.aux i z).film _ _ k')
  exact (congrArg (_ ≫ ·) ((d.row i).up.map_id _)).trans (Category.comp_id _)

end Team
end Surface

omit [Serre.Available] in
public theorem mirrorLaw [Forge.DialLaw] [Bare.Hand] [ZenithLaw] [EdenLaw] [CastLaw] [CanvasLaw]
    [Test.RFLaw] [PackLaw] [PileLaw] [ScannerLaw] : MirrorLaw where
  exists_mirror q d h := (Surface.choose_team h q d).some.mirror

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
