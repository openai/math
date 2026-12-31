module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Blade.RotorBlade
public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Roll

/-!
# Watching sustained parts on partial domains
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keel

open CategoryTheory Filter DG

variable {C D T A : Type*} [Category* C] [Category* D] [Category* T] [Category* A]
variable {G : Graph}

/-- A staggered sequence of diagrams. We will look near the second index. -/
structure Fan (G : Graph) (C : Type*) [Category* C] where
  rep : ℕ → G.Rep C
  step (n : ℕ) : rep n ⟶ rep n.succ

variable (f : Fan G C)

abbrev Fan.sustains (b : G.Rep C) :=
  Blade (f.step 1) (f.step 2) b

def Fan.post (j : C ⥤ D) : Fan G D where
  rep n := (Graph.Rep.postF j).obj (f.rep n)
  step n := (Graph.Rep.postF j).map (f.step n)

/-- A roll occurring as the steady part, with maps natural on its live set. -/
structure Wind (R : Roll G T A) (j : C ⥤ T ⥤ A) where
  i (n x t) : R.live x t →
    (R.obj x t ⟶ (j.obj ((f.rep n).obj x)).obj t)
  p (n x t) : R.live x t →
    ((j.obj ((f.rep n).obj x)).obj t ⟶ R.obj x t)
  retract (n x t) (h) : i n x t h ≫ p n x t h = 𝟙 _
  step (n : ℕ) (x t) (h) :
    (j.map ((f.step n).app x)).app t = p n x t h ≫ i n.succ x t h
  i_test (n x) {t u} (k : t ⟶ u) (ht hu) :
    R.map x k ≫ i n x u hu = i n x t ht ≫ (j.obj ((f.rep n).obj x)).map k
  p_test (n x) {t u} (k : t ⟶ u) (ht hu) :
    (j.obj ((f.rep n).obj x)).map k ≫ p n x u hu = p n x t ht ≫ R.map x k
  p_edge (n) {x y} (e : G.edge x y) (t) (hx hy) :
    (j.map ((f.rep n).map e)).app t ≫ p n y t hy = p n x t hx ≫ R.stroke e t

attribute [reassoc] Wind.i_test Wind.p_test Wind.p_edge Wind.retract

variable {f} {R : Roll G T A} {j : C ⥤ T ⥤ A}
variable {B : G.Rep C} (b : f.sustains B) (w : Wind f R j)

def spun (w : Wind f R j) (x t) (h : R.live x t) :
    Rotor ((j.map ((f.step 1).app x)).app t) ((j.map ((f.step 2).app x)).app t) where
  tip := R.obj x t
  i := w.i 2 x t h
  p := w.p 2 x t h
  retract := w.retract 2 x t h
  fixes := by rw [w.step 1 x t h, Category.assoc, w.retract_assoc]
  fixed := by rw [w.step 2 x t h, w.retract_assoc]
  enters := ⟨w.i 1 x t h, by rw [w.step 1 x t h, w.retract_assoc]⟩
  leaves := ⟨w.p 3 x t h, by rw [w.step 2 x t h, Category.assoc, w.retract, Category.comp_id]⟩

def Wind.frame : R.Frame (B.post j) where
  vertex x := {
    iso t h := ((b.tip x).map (j ⋙ (evaluation _ _).obj t)).uniqueIso (spun w x t h)
    naturality := by
      intro t u k ht hu
      change (j.obj (B.obj x)).map k ≫
          (j.map (b.i.app x)).app u ≫ w.p 2 x u hu =
        ((j.map (b.i.app x)).app t ≫ w.p 2 x t ht) ≫ R.map x k
      rw [NatTrans.naturality_assoc, w.p_test 2 x k ht hu, Category.assoc] }
  naturality := by
    intro x y e t hx hy
    change (j.map (B.map e)).app t ≫
        (j.map (b.i.app y)).app t ≫ w.p 2 y t hy =
      ((j.map (b.i.app x)).app t ≫ w.p 2 x t hx) ≫ R.stroke e t
    rw [← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, b.i.naturality,
      Functor.map_comp, NatTrans.comp_app, Category.assoc, w.p_edge 2 e t hx hy, Category.assoc]

variable {P : Portrait T C A}

theorem Wind.splice (w : Wind f R P.view)
    (c : P.Clean) (x : G.Obj)
    (h : ∀ n, P.Lit ((f.rep n).obj x))
    (r : ∀ᶠ t in P.high, R.live x t)
    (n : ℕ) :
    Splice ((f.step n).app x) ((f.step (n + 1)).app x) := by
  have hr := r.and ((h (n + 2)).and (h n))
  obtain ⟨g,e⟩ := c.full _ hr
    (fun _ a => a.2.1) (fun _ a => a.2.2)
    (fun t a => w.p (n + 2) x t a.1 ≫ w.i n x t a.1)
    (fun k a b => by
      rw [w.p_test_assoc (n + 2) x k a.1 b.1, w.i_test n x k a.1 b.1, Category.assoc])
  refine ⟨g, c.faithful (h _) (h _) _ _ (hr.mono ?_), c.faithful (h _) (h _) _ _ (hr.mono ?_)⟩
  all_goals
    intro t a
    simp only [Functor.map_comp, NatTrans.comp_app, e t a, w.step _ x _ a.1, Category.assoc]
    rw [w.retract_assoc, w.retract_assoc, w.retract_assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Keel
