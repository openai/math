module

public import OAI.NumberTheory.Langlands.Hyper.FreeD
public import OAI.NumberTheory.Langlands.Hyper.Section

/-!
# Free extensions on a site
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {A : Type} [Ring A] [Algebra k A]

namespace Attach

variable {a : DGA k A} {B U V : Type*} [Ring B] [Algebra k B] {b : DGA k B}
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  {g : Grade k U} {h : Grade k V} (r : Attach a g)

abbrev pre (u : V →ₗ[k] U) (hu : h.Degree g 0 u) : Attach a h where
  d := r.d ∘ₗ u
  degree := r.degree.comp hu
  closed _ := r.closed _

variable [CharZero k] (s : Attach b h) (f : a.Hom b)
  (v : U →ₗ[k] V) (hv : g.Degree h 0 v) (dv : ∀ x, s.d (v x) = f (r.d x))

include dv in
def map : r.dga.Hom s.dga :=
  r.lift (s.embedding.comp f) (Free.gen _ _ ∘ₗ v)
    ((Free.degree_gen _ _).comp hv)
    (fun x => (s.d_gen _).trans (congrArg (Free.base _ _) (dv x)))

lemma map_base (x) :
    r.map s f v hv dv (Free.base _ _ x) = Free.base _ _ (f x) := r.lift_base ..

lemma map_gen (x) :
    r.map s f v hv dv (Free.gen _ _ x) = Free.gen _ _ (v x) := r.lift_gen ..

end Attach


/-- Graded generator presheaf. -/
structure Generators (k : Type) [Field k] (C : Type 1) [SmallCategory C] extends Sys k C where
  gr : ∀ X, Grade k (obj X)
  degree {X Y : C} (u : X ⟶ Y) : (gr Y).Degree (gr X) 0 (res u)

/-- Presheaf of free extensions of a DGA.
Allow a nontrivial action on the base, e.g. when descending. -/
structure Tower (a : DGA k A) (C : Type 1) [SmallCategory C] where
  gen : Generators k C
  rel (X) : Attach a (gen.gr X)
  move {X Y : C} (u : X ⟶ Y) : a.Hom a
  move_id (X : C) (x) : move (𝟙 X) x = x
  move_comp {X Y Z : C} (u : X ⟶ Y) (v : Y ⟶ Z) (x) :
    move (u ≫ v) x = move u (move v x)
  compatible {X Y : C} (u : X ⟶ Y) (x) :
    (rel X).d (gen.res u x) = move u ((rel Y).d x)

namespace Tower

variable [CharZero k] {a : DGA k A} (s : Tower a C)

abbrev res {X Y : C} (u : X ⟶ Y) : (s.rel Y).dga.Hom (s.rel X).dga :=
  (s.rel Y).map _ (s.move u) (s.gen.res u) (s.gen.degree u) (s.compatible u)

abbrev V : CDGA k C where
  obj X := (s.rel X).ExtAlg
  str X := (s.rel X).dga
  res := s.res
  res_id X x := by
    induction x using Free.induction a.toSigned (s.gen.gr X) with
    | base => rw [Attach.map_base,move_id]
    | gen => rw [Attach.map_gen,Sys.res_id]; rfl
    | add _ _ hx hy => rw [map_add,hx,hy]
    | mul _ _ hx hy => rw [map_mul,hx,hy]
  res_comp {X Y Z} u v x := by
    induction x using Free.induction a.toSigned (s.gen.gr Z) with
    | base => rw [Attach.map_base,Attach.map_base,Attach.map_base,move_comp]
    | gen => rw [Attach.map_gen,Attach.map_gen,Attach.map_gen,Sys.res_comp]
    | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
    | mul _ _ hx hy => rw [map_mul,map_mul,map_mul,hx,hy]

lemma res_base {X Y : C} (u : X ⟶ Y) (x) :
    s.V.res u (Free.base _ _ x) = Free.base _ _ (s.move u x) :=
  Attach.map_base _ _ _ _ (s.gen.degree u) (s.compatible u) x

lemma res_gen {X Y : C} (u : X ⟶ Y) (x) :
    s.V.res u (Free.gen _ _ x) = Free.gen _ _ (s.gen.res u x) :=
  Attach.map_gen _ _ _ _ (s.gen.degree u) (s.compatible u) x

end Tower

variable {Q : Type} [AddCommGroup Q] [Module k Q] {a : DGA k A} {g : Grade k Q}

/-- A graded generator presheaf mapping to the graded space Q. Extension differential
is routed via this map according to the rule `r`. -/
structure Labelled (C : Type 1) [SmallCategory C] (_r : Attach a g) where
  gen : Generators k C
  q (X) : gen.obj X →ₗ[k] Q
  degree (X) : (gen.gr X).Degree g 0 (q X)
  natural {X Y : C} (u : X ⟶ Y) (x) : q X (gen.res u x) = q Y x

namespace Labelled

variable {r : Attach a g} (E : Labelled C r)

abbrev tower : Tower a C where
  gen := E.gen
  rel X := r.pre _ (E.degree X)
  move _ := .id _
  move_id _ _ := rfl
  move_comp _ _ _ := rfl
  compatible u x := congrArg r.d (E.natural u x)

/-- Candidate weight kernel. -/
structure Kernel (_E : Labelled C r) where
  K : Submodule k Q
  stable : ∀ t, ∀ x ∈ K, g.scale t x ∈ K

variable [CharZero k]

abbrev V := E.tower.V

def base : Section a E.V where
  app X := (E.tower.rel X).embedding
  natural u x := E.tower.res_base u x

namespace Kernel

variable {E} (S : E.Kernel)

abbrev gr := g.sub S.K S.stable

abbrev rel : Attach a S.gr :=
  r.pre S.K.subtype (Grade.degree_zero_iff.mpr fun _ _ => rfl)

structure Lift where
  y (X) : S.K →ₗ[k] E.gen.obj X
  degree (X) : S.gr.Degree (E.gen.gr X) 0 (y X)
  natural {X Y} (u : X ⟶ Y) (x) : E.gen.res u (y Y x) = y X x
  over (X x) : E.q X (y X x) = x.val

namespace Lift

variable {S} (L : S.Lift)

def map (X) : S.rel.dga.Hom (E.V.str X) :=
  S.rel.map (E.tower.rel X) (.id _) (L.y X) (L.degree X)
    (fun x => congrArg r.d (L.over X x))

lemma map_base (X x) : L.map X (Free.base _ _ x) = Free.base _ _ x := by
  erw [map,Attach.map_base]; rfl
lemma map_gen (X x) : L.map X (Free.gen _ _ x) = Free.gen _ _ (L.y X x) := by
  erw [map,Attach.map_gen]

def sec : Section S.rel.dga E.V where
  app := L.map
  natural u x := by
    induction x using Free.induction a.toSigned S.gr with
    | base => rw [map_base,E.tower.res_base,map_base]; rfl
    | gen => rw [map_gen,E.tower.res_gen,map_gen,L.natural]
    | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
    | mul _ _ hx hy => rw [map_mul,map_mul,map_mul,hx,hy]

end Lift
end Kernel
end Labelled
end OAI.NumberTheory.Langlands.Hyper
