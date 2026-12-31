module

public import OAI.NumberTheory.Langlands.DG.QuiverRep
public import Mathlib.Order.Filter.Basic

/-! # Testing diagrams on variable tails -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory Filter DG

/-- Observation from a category `C`, parameterized by a testing category `T`. -/
structure Portrait (T C A : Type*) [Category* T] [Category* C] [Category* A] where
  high : Filter T
  ok : A → Prop
  view : C ⥤ (T ⥤ A)

/-- Raw data for a representation observed on partial domains. No
axioms. -/
structure Roll (G : DG.Graph) (T A : Type*) [Category* T] [Category* A] where
  live : G.Obj → T → Prop
  obj : G.Obj → T → A
  map (i) {t u} (f : t ⟶ u) : obj i t ⟶ obj i u
  stroke {i j} (e : G.edge i j) (t) : obj i t ⟶ obj j t

variable {T S A B C : Type*}
  [Category* T] [Category* S] [Category* A] [Category* B] [Category* C]
  {G H : DG.Graph}

namespace Portrait

variable (P : Portrait T C A)

def Lit (X : C) : Prop := ∀ᶠ t in P.high, P.ok ((P.view.obj X).obj t)

/-- Positive arrows lift uniquely and faithfully. -/
structure Clean : Prop where
  ok {a b} (e : a ≅ b) : P.ok b → P.ok a
  faithful {X Y} (x : P.Lit X) (y : P.Lit Y) (f g : X ⟶ Y) :
    (∀ᶠ t in P.high, (P.view.map f).app t = (P.view.map g).app t) → f = g
  full (p : T → Prop) (hp : ∀ᶠ t in P.high, p t) {X Y}
    (x : ∀ t, p t → P.ok ((P.view.obj X).obj t))
    (y : ∀ t, p t → P.ok ((P.view.obj Y).obj t))
    (f : ∀ t, p t → ((P.view.obj X).obj t ⟶ (P.view.obj Y).obj t))
    (nat : ∀ {t u} (k : t ⟶ u) (ht : p t) (hu : p u),
      (P.view.obj X).map k ≫ f u hu = f t ht ≫ (P.view.obj Y).map k) :
    ∃ g : X ⟶ Y, ∀ t (ht : p t), (P.view.map g).app t = f t ht

end Portrait

namespace Roll

variable (R : Roll G T A)

structure Positive (high : Filter T) (ok : A → Prop) : Prop where
  live (i) : ∀ᶠ t in high, R.live i t
  ok {i t} : R.live i t → ok (R.obj i t)

def Natural : Prop :=
  ∀ {i j} (e : G.edge i j) {t u} (k : t ⟶ u),
    R.live i t → R.live i u → R.live j t → R.live j u →
    R.map i k ≫ R.stroke e u = R.stroke e t ≫ R.map j k

/-- Identification between a vertex and raw data on its domain. -/
structure Vertex (v : T ⥤ A) (i : G.Obj) where
  iso (t) : R.live i t → (v.obj t ≅ R.obj i t)
  naturality {t u} (k : t ⟶ u) (a : R.live i t) (b : R.live i u) :
    v.map k ≫ (iso u b).hom = (iso t a).hom ≫ R.map i k

attribute [reassoc] Vertex.naturality

/-- Identification between a viewed rep and raw data. -/
structure Frame (x : G.Rep (T ⥤ A)) where
  vertex (i) : R.Vertex (x.obj i) i
  naturality {i j} (e : G.edge i j) (t) (a : R.live i t) (b : R.live j t) :
    (x.map e).app t ≫ ((vertex j).iso t b).hom =
    ((vertex i).iso t a).hom ≫ R.stroke e t

attribute [reassoc] Frame.naturality

end Roll

namespace Portrait

variable (P : Portrait T C A)

def Draws (R : Roll G T A) (x : G.Rep C) : Prop :=
  Nonempty (R.Frame (x.post P.view))

abbrev Positive (R : Roll G T A) : Prop := R.Positive P.high P.ok

end Portrait

namespace Portrait

variable {P : Portrait T C A} (p : P.Clean) {R : Roll G T A}
include p

theorem Clean.lit (r : P.Positive R) {i X} (a : R.Vertex (P.view.obj X) i) : P.Lit X :=
  (r.live i).mono fun _ h => p.ok (a.iso _ h) (r.ok h)

theorem Clean.draws (r : P.Positive R) (n : R.Natural)
    (h : ∀ i, ∃ X, Nonempty (R.Vertex (P.view.obj X) i)) :
    ∃ x, P.Draws R x := by
  choose X y using h
  let v i := (y i).some
  have lift {i j} (e : G.edge i j) :
      ∃ f : X i ⟶ X j, ∀ t (u : R.live i t) (w : R.live j t),
        (P.view.map f).app t ≫ ((v j).iso t w).hom =
        ((v i).iso t u).hom ≫ R.stroke e t := by
    obtain ⟨f,hf⟩ := p.full _ ((r.live i).and (r.live j))
      (fun t a => p.ok ((v i).iso t a.1) (r.ok a.1))
      (fun t a => p.ok ((v j).iso t a.2) (r.ok a.2))
      (fun t a => ((v i).iso t a.1).hom ≫ R.stroke e t ≫ ((v j).iso t a.2).inv)
      (by
        intro t u k a b
        rw [← cancel_mono (((v j).iso u b.2).hom)]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, (v i).naturality_assoc k a.1 b.1,
          n e k a.1 b.1 a.2 b.2, (v j).naturality k a.2 b.2, Iso.inv_hom_id_assoc])
    exact ⟨f, fun t u w => by rw [hf t ⟨u,w⟩]; simp⟩
  choose F hF using @lift
  exact ⟨⟨X, F⟩, ⟨⟨v, hF⟩⟩⟩

theorem Clean.id_of_frames (r : P.Positive R) {i X Y}
    (a : R.Vertex (P.view.obj X) i) (b : R.Vertex (P.view.obj Y) i) :
    ∃ f : X ⟶ Y, ∀ t (ht : R.live i t),
    (P.view.map f).app t ≫ (b.iso t ht).hom = (a.iso t ht).hom := by
  obtain ⟨f,h⟩ := p.full _ (r.live i)
    (fun t ht => p.ok (a.iso t ht) (r.ok ht))
    (fun t ht => p.ok (b.iso t ht) (r.ok ht))
    (fun t ht => (a.iso t ht).hom ≫ (b.iso t ht).inv)
    (by
      intro t u k ht hu
      rw [← cancel_mono ((b.iso u hu).hom)]
      simp [a.naturality k ht hu, b.naturality k ht hu])
  exact ⟨f, fun t ht => by simp [h t ht]⟩

theorem Clean.vertex_iso (r : P.Positive R) {i X Y}
    (a : R.Vertex (P.view.obj X) i) (b : R.Vertex (P.view.obj Y) i) :
    ∃ e : X ≅ Y, ∀ t (ht : R.live i t),
    (P.view.map e.hom).app t ≫ (b.iso t ht).hom = (a.iso t ht).hom := by
  obtain ⟨f,h⟩ := p.id_of_frames r a b
  obtain ⟨g,k⟩ := p.id_of_frames r b a
  have x := p.lit r a
  have y := p.lit r b
  refine ⟨⟨f,g,p.faithful x x _ _ ?_,p.faithful y y _ _ ?_⟩,h⟩
  · exact (r.live i).mono fun t ht => by
      rw [← cancel_mono ((a.iso t ht).hom)]
      simp [k t ht, h t ht]
  · exact (r.live i).mono fun t ht => by
      rw [← cancel_mono ((b.iso t ht).hom)]
      simp [k t ht, h t ht]

theorem Clean.agree (r : P.Positive R) {x y : G.Rep C}
    (a : R.Frame (x.post P.view)) (b : R.Frame (y.post P.view)) :
    ∃ e : x ≅ y, ∀ i t (ht : R.live i t),
    (P.view.map (e.hom.app i)).app t ≫ ((b.vertex i).iso t ht).hom =
      ((a.vertex i).iso t ht).hom := by
  choose e h using fun i => p.vertex_iso r (a.vertex i) (b.vertex i)
  refine ⟨Graph.Rep.isoMk e ?_,h⟩
  intro i j u
  refine p.faithful (p.lit r (a.vertex i)) (p.lit r (b.vertex j)) _ _
    (((r.live i).and (r.live j)).mono ?_)
  intro t ht
  rw [← cancel_mono (((b.vertex j).iso t ht.2).hom)]
  have ha := a.naturality u t ht.1 ht.2
  have hb := b.naturality u t ht.1 ht.2
  rw [Functor.map_comp,Functor.map_comp,NatTrans.comp_app,NatTrans.comp_app,
      Category.assoc,Category.assoc,h j t ht.2]
  exact ha.trans (by rw [hb, ← Category.assoc _ (((b.vertex i).iso t ht.1).hom), h i t ht.1])

theorem Clean.unique (r : P.Positive R) {x y : G.Rep C}
    (a : P.Draws R x) (b : P.Draws R y) : Nonempty (x ≅ y) :=
  (p.agree r a.some b.some).nonempty

end Portrait

end OAI.NumberTheory.Langlands.LatticeModifications
