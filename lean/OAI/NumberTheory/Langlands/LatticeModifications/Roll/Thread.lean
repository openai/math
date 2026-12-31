module

public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Roll

/-!
# Threads connecting exposed rolls
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Roll

open CategoryTheory DG Filter

variable {T A B C : Type*} [Category* T] [Category* A] [Category* B] [Category* C] {G : Graph}

/-- Candidate comparison on films; required to be jutting through both
frames only where both are live. -/
structure Thread (R S : Roll G T A) where
  app (i : G.Obj) (t : T) : R.obj i t ⟶ S.obj i t

namespace Thread

variable {R S : Roll G T A} (u : Thread R S)

structure Valid : Prop where
  nat (i) {t v} (k : t ⟶ v) : R.live i t → S.live i t → R.live i v → S.live i v →
    R.map i k ≫ u.app i v = u.app i t ≫ S.map i k
  stroke {i j} (e : G.edge i j) (t) : R.live i t → S.live i t → R.live j t → S.live j t →
    R.stroke e t ≫ u.app j t = u.app i t ≫ S.stroke e t

def post (F : A ⥤ B) : Thread (R.post F) (S.post F) where
  app i t := F.map (u.app i t)

lemma Valid.post {u : Thread R S} (h : u.Valid) (F : A ⥤ B) : (u.post F).Valid where
  nat i _ _ k hr hs hr' hs' := by
    simpa only [F.map_comp] using! congrArg F.map (h.nat i k hr hs hr' hs')
  stroke e t hr hs hr' hs' := by
    simpa only [F.map_comp] using! congrArg F.map (h.stroke e t hr hs hr' hs')

def Through {X Y : G.Rep (T ⥤ A)} (x : R.Frame X) (y : S.Frame Y) (q : X ⟶ Y) : Prop :=
  ∀ i t (hr : R.live i t) (hs : S.live i t),
    (q.app i).app t ≫ ((y.vertex i).iso t hs).hom =
      ((x.vertex i).iso t hr).hom ≫ u.app i t

lemma Valid.lift {P : Portrait T C A} {u : Thread R S} (h : u.Valid) (c : P.Clean)
    (r : P.Positive R) (s : P.Positive S) {X Y : G.Rep C}
    (x : R.Frame (X.post P.view)) (y : S.Frame (Y.post P.view)) :
    ∃ q : X ⟶ Y, u.Through x y ((Graph.Rep.postF P.view).map q) := by
  have vertex i : ∃ q : X.obj i ⟶ Y.obj i, ∀ t (hr : R.live i t) (hs : S.live i t),
      (P.view.map q).app t ≫ ((y.vertex i).iso t hs).hom =
        ((x.vertex i).iso t hr).hom ≫ u.app i t := by
    let f t (b : R.live i t ∧ S.live i t) :=
      ((x.vertex i).iso t b.1).hom ≫ u.app i t ≫ ((y.vertex i).iso t b.2).inv
    have n {t v} (k : t ⟶ v) (a : R.live i t ∧ S.live i t) (b : R.live i v ∧ S.live i v) :
        ((X.post P.view).obj i).map k ≫ f v b = f t a ≫ ((Y.post P.view).obj i).map k := by
      apply (cancel_mono ((y.vertex i).iso v b.2).hom).mp
      dsimp only [f]
      rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        ← Category.assoc, (x.vertex i).naturality k a.1 b.1, Category.assoc,
        h.nat i k a.1 a.2 b.1 b.2]
      symm
      rw [Category.assoc, (y.vertex i).naturality k a.2 b.2,
        Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    obtain ⟨q, hq⟩ := c.full (fun t => R.live i t ∧ S.live i t)
      ((r.live i).and (s.live i)) (X := X.obj i) (Y := Y.obj i)
      (fun t a => c.ok ((x.vertex i).iso t a.1) (r.ok a.1))
      (fun t a => c.ok ((y.vertex i).iso t a.2) (s.ok a.2)) f n
    refine ⟨q, fun t hr hs => ?_⟩
    rw [hq t ⟨hr, hs⟩]
    simp [f]

  choose q hq using vertex
  refine ⟨⟨q, ?_⟩, hq⟩
  intro i j e
  apply c.faithful (c.lit r (x.vertex i)) (c.lit s (y.vertex j))
  filter_upwards [r.live i, s.live i, r.live j, s.live j] with t hr hs hr' hs'
  apply (cancel_mono ((y.vertex j).iso t hs').hom).mp
  have nx : (P.view.map (X.map e)).app t ≫ _ = _ := x.naturality e t hr hr'
  have ny : (P.view.map (Y.map e)).app t ≫ _ = _ := y.naturality e t hs hs'
  rw [P.view.map_comp, P.view.map_comp, NatTrans.comp_app, NatTrans.comp_app,
    Category.assoc, hq j t hr' hs', ← Category.assoc, nx, Category.assoc,
    h.stroke e t hr hs hr' hs']
  symm
  rw [Category.assoc, ny, ← Category.assoc, hq i t hr hs, Category.assoc]

end Thread

end OAI.NumberTheory.Langlands.LatticeModifications.Roll
