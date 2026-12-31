module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Postage
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Loader
public import OAI.NumberTheory.Langlands.LatticeModifications.Scan
public import OAI.NumberTheory.Langlands.Cube.Total
public import OAI.NumberTheory.Langlands.DG.Eff

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

/-!
## Verifying raw engravings by developing edges at exponents

The Yearly posting calculation lets us construct a functor (assignments on caught vertices and edges agree with the scene) by checking relations eventually at high live exponents.
-/

@[expose] public section

open _root_.CategoryTheory DG PIT Filter

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
  {D : DGCat.{0}} {A T : Type}
  [Category.{0} A] [Preadditive A] [Category.{0} T]

variable {G : Graph} (k : Graph.Map H.grove.graph G) (R : Roll G T A) (l : Filter T)

abbrev spot (a : Raw H v) := k.obj (index a)

/-- Proposed high plate reading of all raw MX on grain boxes. -/
abbrev Letter (v : Viewer M) :=
  ∀ (a b : Raw H v), MX M a.box b.box →
    ∀ t, R.obj (spot k a) t ⟶ R.obj (spot k b) t

/-- The partial reel values depend only on posted raw arrow, and assignment of
edge MX values to strokes preserves ops (all eventually). -/
structure LetterOK (m : Letter k R v) : Prop where
  flood_eq (a b) {f g} : (∀ᶠ i in H.st.U.f, flood v f i = flood v g i) →
    ∀ᶠ t in l, m a b f t = m a b g t
  stroke (a b : Raw H v) (e : H.Arrow a.grain b.grain) :
    ∀ᶠ t in l, m a b e.shoot.mx t =
      R.stroke (k.map (i := index a) (j := index b) e) t
  id (a) : ∀ᶠ t in l, m a a (MX.id _ _) t = 𝟙 _
  zero (a b) : ∀ᶠ t in l, m a b 0 t = 0
  add (a b f g) : ∀ᶠ t in l, m a b (f+g) t = m a b f t + m a b g t
  seq (a b c) (f g) : ∀ᶠ t in l, m a c (MX.seq f g) t = m a b f t ≫ m b c g t

variable (x : G.Rep D.Obj) (h : Hinged H v) {a b c : Raw H v}

/-- Scene arrow, defined using a lift (if possible). -/
def fareArrow (f : a ⟶ b) : x.obj (spot k a) ⟶ x.obj (spot k b) :=
  (plate v (x.pre k)).run h f

namespace LetterOK

variable {k x R l} {m : Letter k R v} {s : Scan x R}
  (w : LetterOK k R l m) (d : s.Detects l)

include w d

lemma catch_stroke (e : H.Arrow a.grain b.grain) :
    s.Tracks l ((x.pre k).map (i := index a) (j := index b) e) (m a b e.shoot.mx) := by
  filter_upwards [w.stroke a b e, d.live (spot k a), d.live (spot k b)] with t p r u
  rw [p]
  exact d.stroke _ r u

lemma tracks {f : a ⟶ b} {p} (g : Posted f p) :
    s.Tracks l (fareArrow k x h f) (m a b p) := by
  unfold fareArrow Etch.run
  split
  · rename_i z
    subst f
    filter_upwards [w.flood_eq a b (g.agree (.zero a b)), w.zero a b, d.live (spot k a),
      d.live (spot k b)] with t eq r i j
    rw [eq, r]
    exact d.zero i j
  · rename_i z
    let q := h.onto (Yard.forward z) f
    have k' : Posted f q.choose.shoot.mx := by
      nth_rw 1 [← q.choose_spec]
      exact .edge _
    filter_upwards [w.flood_eq a b (g.agree k'),
      w.catch_stroke d (a := a) (b := b) q.choose] with t e r
    rw [e]
    exact r

lemma catch_edge (e : H.Arrow a.grain b.grain) :
    fareArrow k x h (catchEdge a b e) =
      (x.pre k).map (i := index a) (j := index b) e := by
  apply d.eq
  filter_upwards [w.tracks h d (.edge (a := a) (b := b) e),
    w.catch_stroke d (a := a) (b := b) e] with _ g r
  exact ⟨_,g,r⟩

def functor (w : LetterOK k R l m) (d : s.Detects l) : Raw H v ⥤ D.Obj where
  obj a := x.obj (spot k a)
  map := fareArrow k x h
  map_id a := by
    apply d.eq
    filter_upwards [w.tracks h d (.id a), w.id a, d.live (spot k a)] with _ i e r
    rw [e] at i
    exact ⟨_,i,d.refl r⟩
  map_comp {a b c} f g := by
    obtain ⟨u,r⟩ := Posted.exists_mx h f
    obtain ⟨v,p⟩ := Posted.exists_mx h g
    apply d.eq
    filter_upwards [w.tracks h d (r.seq p), w.seq a b c u v,
      w.tracks h d r, w.tracks h d p] with _ i e j z
    rw [e] at i
    exact ⟨_,i,d.seq j z⟩

instance : (w.functor h d).Additive where
  map_add := by
    intro a b f g
    obtain ⟨u,r⟩ := Posted.exists_mx h f
    obtain ⟨v,p⟩ := Posted.exists_mx h g
    change fareArrow k x h _ = _
    apply d.eq
    filter_upwards [w.tracks h d (r.add p), w.add a b u v,
      w.tracks h d r, w.tracks h d p] with _ i e j z
    rw [e] at i
    exact ⟨_,i,d.add j z⟩

lemma verified (h : Hinged H v) :
    Etch.Verified.{0,0,0,0} (plate v (x.pre k)) := by
  intro _ _ _ _ _ test
  refine test _ (𝟭 _) (w.functor h d) (fun _ => Iso.refl _) ?_
  intro a b e
  change (x.pre k).map (i := index a) (j := index b) e ≫ 𝟙 _ =
    𝟙 _ ≫ fareArrow k x h (catchEdge a b e)
  simpa only [Category.comp_id, Category.id_comp] using (w.catch_edge h d (a := a) (b := b) e).symm

end LetterOK

/-- Given an engraving, the arrows `fareArrow` are conjugate to its action. -/
lemma fits_fareArrow {j : Enh (cpx (Raw H v)) D}
    (e : x.pre k ≅ (caught H v).post (cpx.ι _ ⋙ j.h)) (f : a ⟶ b) :
    fareArrow k x h f ≫ (Graph.Rep.isoAt e (index b)).hom =
      (Graph.Rep.isoAt e (index a)).hom ≫ j.h.map ((cpx.ι _).map f) :=
  (plateFits (k := 𝟭 D.Obj) (x := x.pre k) (F := cpx.ι (Raw H v) ⋙ j.h) e).run h f

end

/-!
## Detectors for null cube totals
-/

@[expose] public section

open _root_.CategoryTheory Limits DG Cube Filter

namespace Crow

variable {G : Graph} {T A : Type} [SmallCategory T] [SmallCategory A]
    [Preadditive A] [Linear ℚ A] {D : DGCat.{0}} {x : G.Rep D.Obj}
    {R : Roll G T A} (s : Scan x R) (l : Filter T) {n : ℕ}

/-- At this test value the cube is seen as acyclic on live plates. -/
def Flash (t : T) (i : Vtx n → G.Obj) (X : Vtx n ⥤ D.Obj) : Prop :=
  (∀ v, R.live (i v) t) ∧
    ∃ (Y : Vtx n ⥤ A) (_ : cpx.Acyclic (tot Y))
      (c : ∀ v, x.obj (i v) ≅ X.obj v)
      (b : ∀ v, R.obj (i v) t ≅ Y.obj v),
    ∀ {v w} (e : v ⟶ w),
      ∃ f g, s.sees t f g ∧
        f ≫ (c w).hom = (c v).hom ≫ X.map e ∧
        g ≫ (b w).hom = (b v).hom ≫ Y.map e

/-- Detect a null total by viewing all vertices and edges at once. -/
structure Shows : Prop extends s.Detects l where
  null {B : Type} [SmallCategory B] [Preadditive B] [Linear ℚ B] {n : ℕ}
    (j : Enh (cpx B) D) (X : Vtx n ⥤ B) (i : Vtx n → G.Obj) :
    (∀ᶠ t in l, Flash s t i (X ⋙ cpx.ι _ ⋙ j.h)) →
      IsZero (j.h.obj (tot X))

end Crow

end

/-!
## Cube detector criterion via letters
-/

@[expose] public section

open _root_.CategoryTheory Limits DG Cube PIT Filter

private lemma iso_push {C : Type} [SmallCategory C] {a b u v : C} {f : a ⟶ b}
    [IsIso f] {g : u ⟶ v} {x : a ≅ u} {y : b ≅ v}
    (e : f ≫ y.hom = x.hom ≫ g) : IsIso g := by
  have : IsIso (x.hom ≫ g) := by rw [← e]; infer_instance
  exact IsIso.of_isIso_comp_left x.hom _

namespace LetterOK

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
    {D : DGCat.{0}} {A T : Type} [SmallCategory T] [SmallCategory A] [Preadditive A]
    {G : Graph} {k : H.grove.graph.Map G} {R : Roll G T A} {l : Filter T}
    {x : G.Rep D.Obj} {s : Scan x R} {m : Letter k R v}
    {j : Enh (cpx (Raw H v)) D}

variable (w : LetterOK k R l m) (h : Hinged H v)
include w h

lemma iso (d : s.Detects l) (r : ReadsRaw (x.pre k) j)
    {a b : Raw H v} {f : a ⟶ b} {p} (post : Posted f p)
    (ok : ∀ᶠ t in l, IsIso (m a b p t)) :
    IsIso (j.h.map ((cpx.ι _).map f)) := by
  have : IsIso (fareArrow k x h f) := d.iso <|
    (Filter.Eventually.and (w.tracks h d post) ok).mono fun _ q => ⟨_,q⟩
  exact iso_push (fits_fareArrow k x h r.some.symm f)

variable [Linear ℚ A] {n : ℕ}

lemma null (d : Crow.Shows s l) (r : ReadsRaw (x.pre k) j)
    (X : Vtx n ⥤ Raw H v)
    (p : ∀ {a b}, a ≤ b → MX M (X.obj a).box (X.obj b).box)
    (post : ∀ {a b} (g : a ⟶ b), Posted (X.map g) (p (Cube.le g)))
    (ok : ∀ᶠ t in l, ∃ (Y : Vtx n ⥤ A) (_ : cpx.Acyclic (tot Y))
      (e : ∀ a, R.obj (spot k (X.obj a)) t ≅ Y.obj a),
      ∀ {a b} (g : a ⟶ b), m _ _ (p (Cube.le g)) t ≫ (e b).hom = (e a).hom ≫ Y.map g) :
    IsZero (j.h.obj (tot X)) := by
  let i a := spot k (X.obj a)
  apply d.null j X i
  have live := eventually_all.mpr (fun a => d.live (i a))
  have : ∀ a b : Vtx n, Subsingleton (a ⟶ b) :=
    fun _ _ => ⟨fun _ _ => funext fun _ => Subsingleton.elim ..⟩
  have tracks : ∀ᶠ t in l, ∀ (a b : Vtx n) (g : a ⟶ b),
      s.sees t (fareArrow k x h (X.map g)) (m _ _ (p (Cube.le g)) t) :=
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
      eventually_all.mpr fun g => w.tracks h d.toDetects (post g)
  filter_upwards [live, tracks, ok] with t b see y
  obtain ⟨Y, ac, e, nat⟩ := y
  exact ⟨b, Y, ac, fun a => Graph.Rep.isoAt r.some.symm (index (X.obj a)), e,
    fun {_ _} g => ⟨_,_,see _ _ g, fits_fareArrow k x h r.some.symm _, nat g⟩⟩

end LetterOK

end

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
