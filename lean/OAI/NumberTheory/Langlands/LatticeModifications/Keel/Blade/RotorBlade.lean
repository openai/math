module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Rotor
public import OAI.NumberTheory.Langlands.DG.QuiverRep

/-!
# Steady parts in representations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keel

open CategoryTheory DG

variable {G : Graph} {C D : Type*} [Category* C] [Category* D]
variable {X Y Z : G.Rep C}

/-- Objectwise sustained part of a pair. Inclusion and projection are
natural; the factorizations need not be. -/
structure Blade (f : X ⟶ Y) (g : Y ⟶ Z) (B : G.Rep C) where
  i : B ⟶ Y
  p : Y ⟶ B
  retract : i ≫ p = 𝟙 _
  fixes : f ≫ p ≫ i = f
  fixed : p ≫ i ≫ g = g
  enters (x) : ∃ t, t ≫ f.app x = i.app x
  leaves (x) : ∃ t, g.app x ≫ t = p.app x

namespace Blade

variable {f : X ⟶ Y} {g : Y ⟶ Z} {B : G.Rep C}

def tip (b : Blade f g B) (x : G.Obj) : Rotor (f.app x) (g.app x) where
  tip := B.obj x
  i := b.i.app x
  p := b.p.app x
  retract := congrArg (fun f => f.app x) b.retract
  fixes := congrArg (fun f => f.app x) b.fixes
  fixed := congrArg (fun f => f.app x) b.fixed
  enters := b.enters x
  leaves := b.leaves x

def uniqueIso {A : G.Rep C} (a : Blade f g A) (b : Blade f g B) : A ≅ B where
  hom := a.i ≫ b.p
  inv := b.i ≫ a.p
  hom_inv_id := Graph.Rep.hom_ext fun x =>
    ((a.tip x).uniqueIso (b.tip x)).hom_inv_id
  inv_hom_id := Graph.Rep.hom_ext fun x =>
    ((a.tip x).uniqueIso (b.tip x)).inv_hom_id

theorem assemble (h : ∀ x, Nonempty (Rotor (f.app x) (g.app x))) :
    ∃ B, Nonempty (Blade f g B) := by
  let t (x) := (h x).some
  let B : G.Rep C :=
    { obj := fun x => (t x).tip
      map := fun {x y} e => (t x).i ≫ Y.map e ≫ (t y).p }
  let i : B ⟶ Y :=
    ⟨fun x => (t x).i, fun {x y} e => by
      dsimp [B]
      rw [Category.assoc, Category.assoc]
      exact (t x).i_sq (t y) (f.naturality e).symm⟩
  let p : Y ⟶ B :=
    ⟨fun x => (t x).p, fun {x y} e => by
      exact ((t x).p_sq (t y) (g.naturality e).symm).symm⟩
  exact ⟨B, ⟨{
    i := i
    p := p
    retract := Graph.Rep.hom_ext fun x => (t x).retract
    fixes := Graph.Rep.hom_ext fun x => (t x).fixes
    fixed := Graph.Rep.hom_ext fun x => (t x).fixed
    enters x := (t x).enters
    leaves x := (t x).leaves
  }⟩⟩

def post (b : Blade f g B) (F : C ⥤ D) :
    Blade ((Graph.Rep.postF F).map f) ((Graph.Rep.postF F).map g) ((Graph.Rep.postF F).obj B) where
  i := (Graph.Rep.postF F).map b.i
  p := (Graph.Rep.postF F).map b.p
  retract := by
    rw [← Functor.map_comp, b.retract, CategoryTheory.Functor.map_id]
  fixes := by rw [← Functor.map_comp, ← Functor.map_comp, b.fixes]
  fixed := by rw [← Functor.map_comp, ← Functor.map_comp, b.fixed]
  enters x := ((b.tip x).map F).enters
  leaves x := ((b.tip x).map F).leaves

end Blade

end OAI.NumberTheory.Langlands.LatticeModifications.Keel
