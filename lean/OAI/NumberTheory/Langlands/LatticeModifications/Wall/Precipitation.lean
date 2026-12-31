module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Iris
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ScepterWeather
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.GlowAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.PointMarkerAPI.PointLift
import OAI.NumberTheory.Langlands.AG.Space.AlgPoint
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Echo
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # Activating all the probes -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {O U : Layer S} {D : Setting R}
  {a : ℕ} {q : Eon} {h : q.Valid S a} {i : R.I}
  {p : Reading D O} {r : Reading D U}

private abbrev projectLow (U : Layer S) {l : ℕ∞} (e : l ≤ U.level) :=
  U.spBase ≫ S.forget e

variable [Subsingleton R.I]
  [MarkerAPI R.p R.k R.n R.E] [PointMarkerAPI R.p R.k R.n R.E]

private lemma named_pick (e : (q.l : ℕ∞) ≤ U.level) (r : Reading D U)
    {K : Type} [Field K] [Algebra R.k K] [PerfectRing K R.p] [IsAlgClosed K]
    (x : U.sp (CommAlgCat.of R.k K)) (z : h.piece i _)
    (eq : (projectLow U e).app x = (h.project i).app z) :
    ∃ b, h.Named i b z ∧ ∃ d, r.pick b.inspector d = x := by
  obtain ⟨y,d⟩ := Shape.forget_full _ (U.spBase.app x)
  obtain ⟨b,w,rfl⟩ := lamp_name y z (by rw [← eq, comp_app, ← d,Shape.forget_forget])
  exact ⟨b,w,r.surj _ _ d.symm⟩

omit [PointMarkerAPI R.p R.k R.n R.E] [Subsingleton R.I] in
private lemma some_piece (ra : S.EnoughRadius i a) (e : (q.l : ℕ∞) ≤ U.level)
    (x : U.sp.Pt) (m : x ∈ U.reed.heath i) :
    ptMap (projectLow U e) x ∈ Set.range (ptMap (h.project i)) := by
  induction x with | _ A x t =>
    obtain ⟨y,d⟩ := Shape.forget_full _ (U.spBase.app x)
    have k := h.reach_out i _ ra (m (point y t) (by rw [ptMap_point,ptMap_point,d]))
    rwa [ptMap_point,comp_app,← d,Shape.forget_forget, ← ptMap_point]

variable [ReelBase R]

structure Corona (g : h.Iris i p) (r : Reading D U) where
  le : (q.l : ℕ∞) ≤ U.level
  probe : g.J → U.reed.Map (h.reed i Unit)
  reads (j) : (probe j).Reads r.scan (h.light i (g.y j))

namespace Corona

open Langlands

variable {g : h.Iris i p} (c : Corona g r)

def patch (j : g.J) : Set U.sp.Pt :=
  ptMap (c.probe j).f ⁻¹' h.band i Unit

variable [Lamp.GlowAPI R]

lemma covers (ra : S.EnoughRadius i a) (x : U.sp.Pt) (m : x ∈ U.reed.heath i) :
    ∃ j, x ∈ c.patch j := by
  obtain ⟨z,e⟩ := some_piece (h:=h) ra c.le x m
  obtain ⟨y,rfl,-⟩ := (pb.isPullback ..).exists_pt _ _ e.symm
  obtain ⟨K,_,_,_,_,_,y,rfl⟩ := pointAlgPerfect R.p y

  obtain ⟨b,w,d,u⟩ := named_pick c.le r _ _ y.property
  obtain ⟨j,s,t⟩ := g.cover _ (h.sector_band i (point y.1.2 ⊥)) d
  refine ⟨j, ?_⟩
  rw [ptMap_point]
  change point y.1.1 _ ∈ _
  erw [← u, patch, Set.mem_preimage,ptMap_point,c.reads j]
  exact ((Lamp.GlowAPI.shines h i (g.clear j) (Field.toIsField K) b _ w d () ⊥).mpr
    ⟨(s.trans (w.sector ⊥)).symm,t⟩).cap _

lemma view {u : U.reed.Map O.reed} (v : u.Reads r.scan p.scan) (j : g.J)
    {K : Type} [Field K] [Algebra R.k K] [PerfectRing K R.p] [IsAlgClosed K]
    (x : U.sp (CommAlgCat.of R.k K)) (z : h.piece i _)
    (t : palette.Picked ((c.probe j).f.app x) z ()) :
    (g.f j).app z = u.f.app x := by
  obtain ⟨b,w,d,rfl⟩ := named_pick c.le r x z (((c.probe j).base x).symm.trans t.over)
  erw [c.reads j] at t
  erw [v]
  exact g.pick j b z w d
    (((Lamp.GlowAPI.shines h i (g.clear j) (Field.toIsField K) b z w d () ⊥).mp t).2)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Corona

end

/-! # Focusing a probe on the temple -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Corona

open AG Space _root_.CategoryTheory Shape

private lemma field_test (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
    {X Y : Space k} (x : Reduced X) (y : Charted Y) {f g : X ⟶ Y}
    (e : ∀ {K : Type} [Field K] [Algebra k K] [PerfectRing K p] [IsAlgClosed K]
      (z : X (CommAlgCat.of k K)), f.app z = g.app z) :
    f = g := by
  obtain ⟨u,d⟩ := y.diagonal.exists_lift x
    (pb.lift f g (show f ≫ toPt Y = _ by exact hom_ext fun _ _ => rfl)) (by
      rintro _ ⟨z,rfl⟩
      obtain ⟨K,_,_,_,_,_,z,rfl⟩ := pointAlgPerfect p z
      refine ⟨point (f.app z) ⊥,?_⟩
      rw [ptMap_point,ptMap_point]
      exact congrArg (point · ⊥) (Subtype.ext (Prod.ext rfl (e z))))
  exact (congrArg (· ≫ pb.fst ..) d).symm.trans (congrArg (· ≫ pb.snd ..) d)

variable {R : Roster} {S : Shape R} {O U : Layer S} {D : Setting R}
  {a : ℕ} {q : Eon} {h : q.Valid S a} {i : R.I}
  {p : Reading D O} {r : Reading D U} {g : h.Iris i p}
  [Subsingleton R.I] [WrapAPI R.k] [GD.TempleAPI R.k]
  [MarkerAPI R.p R.k R.n R.E] [PointMarkerAPI R.p R.k R.n R.E]
  [ReelBase R] [Lamp.GlowAPI R]

lemma focus (c : Corona g r) {u : U.reed.Map O.reed} (v : u.Reads r.scan p.scan)
    (o : Charted O.sp)
    {X : Space R.k} {G : GD X} {f : X ⟶ U.sp} (F : GD.Map G U.spAct.gd f)
    (rx : Reduced X) (j : g.J) (m : ∀ x, ptMap f x ∈ c.patch j) :
    (F.trans u.eqv.map).Temple := by
  let P := h.ppAct i
  let Q := palette.action P Unit
  let w := (F.trans (c.probe j).eqv.map).trans (Reed.repeatMap Q)
  obtain ⟨b⟩ := palette.exists_multi (ReelBase.branch h i) Unit
  obtain ⟨l,L,s,t⟩ := (b.equivariant P).cart_over.cover b.classifier.closedImm rx w (by
    rw [b.range_mark,Category.comp_id]
    rintro _ ⟨x,rfl⟩; rw [ptMap_comp]; exact m x)
  let d := L.trans (palette.copy_fst P Unit).map
  have e : (l ≫ prod.fst) ≫ g.f j = f ≫ u.f := by
    refine field_test R.p rx o ?_
    intro K _ _ _ _ z
    rw [comp_app, comp_app, comp_app]
    apply c.view v
    have k : IsField (CommAlgCat.of R.k K) := Field.toIsField K
    have n : b.mark.app (l.app z) = _ := congrArg (·.app z) s
    erw [← n]
    obtain ⟨_,_,e⟩ := palette.exists_leaf k (l.app z)
    rw [← e]
    exact b.pick k _ _

  refine ((g.temple j).pre d).congr e (hom_ext fun _ z => Reframe.Arrow.ext
    (((d.trans (g.map j)).src z).trans
      ((congrArg (·.app (G.src.app z)) e).trans ((F.trans u.eqv.map).src z).symm)) ?_)
  have a : (d.arr.app z).val.1.actor = Actor.lower c.le (F.arr.app z).actor :=
    congrArg (fun h : G.arr ⟶ Q.gd.arr => (Hom.app h z).val.1.actor) t
  change ((g.map j).arr.app _).actor = _
  rw [g.actor,a,Actor.lower_lower]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Corona

end

/-! # Activating the probe cover on a rig -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Eon.Valid Shape

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {a : ℕ} {q : Eon} {h : q.Valid S a} {i : R.I} {X Y : A.Rig}

private lemma upgrade [ReelBase R] [ScreenAPI R] [ScanAPI R]
    (s : A.Armed) (g : h.Iris i X.r) :
    ∃ Y, X ≤ Y ∧ Nonempty (Corona g Y.r) := by
  choose U hu m t using fun j => ScanAPI.realize (h.light i (g.y j)) (h.reed_valid i Unit)
  choose V v _ using fun j => s.above_screen (hu j) 0
  obtain ⟨Z,_,l⟩ := s.above_screen (U:=X.screen) X.cell.holds.valid q.l
  obtain ⟨Y,d⟩ := s.upper_many (Sum.elim (fun b : Bool => if b then X else Z) V)
  have ⟨b⟩ : Z ≤ Y := d (.inl false)
  let u j := Classical.choice (Screen.le_iff.mp
    ((v j).trans (Ordnance.Rig.screen_le (d (.inr j)))))
  refine ⟨Y,d (.inl true), ⟨⟨le_trans (by exact_mod_cast l) b.map.layer.le,
    fun j => (u j).map.reed.trans (m j),fun j => ?_⟩⟩⟩
  exact Reed.Map.Reads.trans (show (u j).map.reed.Reads _ (U j).reading.scan
    from (u j).reads) (t j)

private lemma temple_land [GD.TempleAPI R.k] (b : A.Body) (o : Charted X.O.sp)
    (w : X.Arrow Y) (z : Y.farm.special.gd.Pixel)
    (t : ((z.map.trans Y.farm.special.gdMap).trans w.map.layer.sp_equivariant.map).Temple) :
    (z.map.trans w.special.gdMap).Temple := by
  have sq : IsPullback X.M.spIncl X.M.special.map X.M.map X.O.spIncl := pb.isPullback ..
  obtain ⟨L,l⟩ := X.nice.ample
  refine GD.TempleAPI.projective (b:=X.farm.special.gdMap) ?_ (b.day X.cell).chart o
    X.M.special.equivariant.reed_cart (L.line.pull X.M.equivariant_spIncl.map)
    (l.base sq) (X.nice.proper.universallyClosed.base sq)
  have e : (z.inc ≫ Y.farm.special.map) ≫ w.map.layer.sp =
      (z.inc ≫ w.special.map) ≫ X.farm.special.map := by
    rw [Category.assoc,Category.assoc,w.special.over]
  refine t.congr e (hom_ext fun _ x => Reframe.Arrow.ext
    ((((z.map.trans Y.farm.special.gdMap).trans w.map.layer.sp_equivariant.map).src x).trans
    ((congrArg (·.app (z.gd.src.app x)) e).trans
      (((z.map.trans w.special.gdMap).trans X.farm.special.gdMap).src x).symm)) ?_)
  change Actor.lower _ (Actor.lower _ _) = Actor.lower _ (Actor.lower _ _)
  simp only [Actor.lower_lower]

variable [Subsingleton R.I] [WrapAPI R.k] [GD.TempleAPI R.k]
  [MarkerAPI R.p R.k R.n R.E] [PointMarkerAPI R.p R.k R.n R.E]
  [ReelBase R] [Lamp.GlowAPI R] [ScanAPI R]

private lemma clouds (b : A.Body) {g : h.Iris i X.r} (w : X.Arrow Y)
    (c : Corona g Y.r) (r : S.EnoughRadius i a) :
    w.Clouds i := by
  let k : (h.reed i Unit).act.gd.Pixel := ⟨_,h.band_closed ..,h.band_stable i Unit⟩
  let z j := (k.pull (c.probe j).eqv.map).pull Y.farm.special.gdMap
  refine ⟨_,Set.finite_range z,?_,fun y hy => ?_⟩
  · rintro _ ⟨j,rfl⟩
    have o := (ScanAPI.sp X.cell.holds.valid).chart
    apply temple_land b o
    refine c.focus (u:=w.map.layer.reed) w.reads o _ (z j).reduced j (fun x => ?_)
    rw [ptMap_comp]
    exact (z j).mem x
  obtain ⟨j,m⟩ := c.covers r _ hy
  exact ⟨_,⟨j,rfl⟩,m⟩

variable [ScreenAPI R] [S.IrisAPI] [BasicMarkAPI R.p R.k R.n R.E]

lemma weather : S.Weather where
  clouds s b p X i := by
    obtain ⟨a,r⟩ := BasicMarkAPI.bound (p:=R.p) (k:=R.k) R.σ (S.profile i).word
    obtain ⟨_,⟨g⟩⟩ := IrisAPI.prism X.cell.holds.valid (b.high.trans X.high) p X.r i a 0
    obtain ⟨Y,⟨w⟩,⟨c⟩⟩ := upgrade s g
    exact ⟨Y,w,clouds b w c r⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end
