module
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Paint
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Fair
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Leaf

/-!
# Solo and joint displays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt



open scoped Ac
-- For elaboration performance at definitional equalities through stacked diagrams.
set_option backward.isDefEq.lazyProjDelta false

open Filter Topology Supply PIT Matches Month _root_.CategoryTheory

variable {I : Type} {M : Machine I} {U : UFrame I} {v : Viewer M}

open DG Probe

variable {ι : Type} {d : ι → ℕ} {s : Set (ι → ℚ)}

variable [Db.Law]

abbrev Gust (M : Machine I) := ∀ i, (M.bench i).S.Move

abbrev liftLink (m : Gust M) {p q} (f : Link v p q) : Link v p q :=
  fun i => surf (v.lamp i).eye.store (m i) (f i)

abbrev glance (a : Album U v) (x : Post M) :=
  read (a.look x) ⋙ field U v

variable {C : Type} [Category.{0} C] [Preadditive C]

variable (l : Letter U v C) (t : Staff U v d s) (w : Staff U v d polar.set)
variable (L : C ⥤ SubLine d s ⥤ (vista U v).Obj)
variable (J : C ⥤ SubLine d s ⥤ Pole d ⥤ (vista U v).Obj)

/-- A solo reading (only on selected pairs). -/
structure Solo (m : Gust M) (good : C → SubLine d s → Prop) where
  row c : (L.obj c).Additive
  face c p (h : good c p) :
    Print U v ((l.tile c).mul (t.tile p)) ((L.obj c).obj p)
  forSlot {c d p} (u z) (f : c ⟶ d) :
    Stroke (face c p u) (face d p z) ((liftLink m (l.link f)).wr _)
      ((L.map f).app p)
  forScene {c p q} (u z) (n) :
    Stroke (face c p u) (face c q z) ((t.line p q n).wl _)
      ((L.obj c).map (SubLine.edge p q n))

/-- An auxiliary pole reading with a packet context. -/
structure Echo (c : Post M) (x : Post M) (G : Pole d ⥤ (vista U v).Obj) where
  add : G.Additive
  face p : Print U v ((c.mul (w.tile p)).mul x) (G.obj p)
  edge p q n : Stroke (face p) (face q) (((w.line p q n).wl _).wr _)
    (G.map (SubLine.edge p q n))

/-- Joint reading. -/
structure Pair (m : Gust M) where
  row c : (J.obj c).Additive
  echo c p : Echo w (l.tile c) (t.tile p) ((J.obj c).obj p)
  forSlot {c d} (f : c ⟶ d) (p z) :
    Stroke ((echo c p).face z) ((echo d p).face z)
      (((liftLink m (l.link f)).wr _).wr _) (((J.map f).app p).app z)
  forScene c p q n z :
    Stroke ((echo c p).face z) ((echo c q).face z) ((t.line p q n).wl _)
      (((J.obj c).map (SubLine.edge p q n)).app z)

lemma Stroke.agree {p q X Y} {f g : Link v p q} {b : Print U v p X} {e : Print U v q Y}
    {h} (s : Stroke b e f h) (u : ∀ᶠ i in U.f, f i = g i) :
    Stroke b e g h := by
  have w : fire U f = fire U g := Month.ext (by
    filter_upwards [ink_fire (U := U) f,ink_fire (U := U) g,u] with i x y z; rw [x,y,z])
  unfold Stroke; rw [← w]; exact s

variable {l t w L J}
variable {a : Album U v}

open Album

variable {c : C} {x} {G : Pole d ⥤ (vista U v).Obj}
variable (r : Echo w (l.tile c) x G) (k : a.Staked x)

def Echo.cast : (a.leaf l w).obj c ⋙ glance a x ≅ G :=
  NatIso.ofComponents (fun p => a.exhibit k (r.face p)) (by
    intro p q
    have := r.add
    refine per_arrow _ _ _ _ fun n => ?_
    rw [Functor.comp_map,a.leaf_edge]
    exact exhibit_slot _ ((r.edge p q n).agree ((w.clear p q n).mono
      fun i h => congrArg (Mat.wr · (x i)) ((Banked.wl h (l.tile c i)).fixed _).symm)))

variable [GenerationAPI] [RoofLaw] [BUP.Law] [U.CI]
variable (ht : a.Plays t)

local instance (x : Month U a.Hearts) :
    (((a.score t ht).band).flip.obj x).Additive :=
  inferInstanceAs (((a.score t ht).band) ⋙ (evaluation ..).obj x).Additive

lemma Solo.dawn {good} (e : Solo l t L a.move good) :
    let B := a.letter l ⋙ (a.score t ht).chart
    (∀ c p, good c p → Cash (harbor U (LampYear v)) ((B.obj c).obj p)) ∧
    Nonempty (Gauze good B L) := by
  intro B
  refine ⟨fun c p h => a.exhibit_cash (ht p) (e.face c p h),
    ⟨⟨fun c p h => a.exhibit (ht p) (e.face c p h), ?_, ?_⟩⟩⟩
  · intro c p q u z
    have := e.row c
    change ∀ f, ((((a.score t ht).band).flip.obj (a.page (l.tile c))) ⋙
      field U v).map f ≫ _ = _
    refine per_arrow _ _ _ _ fun n => ?_
    rw [Functor.comp_map,Functor.flip_obj_map,Scores.band_edge]
    exact exhibit_scene (a.tack t p q n) (e.forScene u z n)
  · intro c d p u z f
    exact exhibit_slot (l.link f) (e.forSlot u z f)

private abbrev trip :=
  a.leaf l w ⋙ turn (a.score t ht).chart

variable (e : Pair l t w J a.move)

private def pairRow (c : C) :
    (trip (l := l) (w := w) ht).obj c ≅ J.obj c :=
  NatIso.ofComponents ((fun p => (e.echo c p).cast (ht p))) (by
    intro p q f
    ext z
    have := e.row c
    let H := (((a.score t ht).band).flip.obj (a.page ((l.tile c).mul (w.tile z)))) ⋙
      field U v
    refine per_arrow H (J.obj c ⋙ (evaluation ..).obj z)
      (a.exhibit (ht p) ((e.echo c p).face z)).hom (a.exhibit (ht q) ((e.echo c q).face z)).hom
      (fun n => ?_) f
    unfold H; rw [Functor.comp_map,Functor.flip_obj_map,Scores.band_edge]
    exact exhibit_scene (a.tack t p q n) (e.forScene c p q n z))

omit [RoofLaw] [BUP.Law] [U.CI]

include e in
lemma Pair.joint :
    Nonempty (a.leaf l w ⋙ turn (a.score t ht).chart ≅ J) :=
  ⟨NatIso.ofComponents (pairRow ht e) (by
    intro c d f
    ext p z
    exact exhibit_slot (h := ht p) ((l.link f).wr (w.tile z))
      ((e.forSlot f p z).agree (.of_forall (fun i =>
        congrArg (Mat.wr · (t.tile p i)) (surf_wr _ (a.move i) (l.link f i) (w.tile z i)).symm))))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt
