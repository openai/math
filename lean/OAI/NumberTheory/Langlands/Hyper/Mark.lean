module

public import OAI.NumberTheory.Langlands.Hyper.Tower

/-!
# Scaling extensions by degree
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

variable {k : Type} [Field k] [CharZero k]
  {A : Type} [Ring A] [Algebra k A]
  {U Q : Type*} [AddCommGroup U] [Module k U] [AddCommGroup Q] [Module k Q]

namespace Grade

variable {g : Grade k U} {h : Grade k Q} (c : ℤ → k)

def mark (g : Grade k U) (c : ℤ → k) : U →ₗ[k] U :=
  g.assemble fun i => c i • (g.piece i).subtype

lemma Homog.mark {i x} (hx : g.Homog i x) : g.mark c x = c i • x := by
  rw [Grade.mark,hx.assemble]; rfl

lemma Degree.mark {f : U →ₗ[k] Q} (hf : g.Degree h 0 f) (x) :
    h.mark c (f x) = f (g.mark c x) := by
  induction x using g.induction with
  | homog i x hx => rw [hx.mark,(hf.pres hx).mark,map_smul]
  | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

lemma degree_mark (g : Grade k U) (c : ℤ → k) : g.Degree g 0 (g.mark c) :=
  degree_zero_iff.mpr fun t x => ((g.degree_scale t).mark c x).symm

end Grade

namespace Attach

variable {a : DGA k A} {g : Grade k Q} {h : Grade k U} {r : Attach a g}

/-- In particular, take scaling by a unit according to an extra grading (generator
grade prescribed as a function of cohomological degree). -/
structure Mark (r : Attach a g) where
  c : ℤ → k
  f : a.Hom a
  eq : ∀ x, r.d (g.mark c x) = f (r.d x)


namespace Mark

variable (m : r.Mark)

def act : r.dga.Hom r.dga :=
  r.map _ m.f _ (g.degree_mark m.c) m.eq

lemma act_base (x) : m.act (Free.base _ _ x) = Free.base _ _ (m.f x) :=
  map_base _ _ _ _ _ m.eq _

lemma act_gen (x) : m.act (Free.gen _ _ x) = Free.gen _ _ (g.mark m.c x) :=
  map_gen _ _ _ _ _ m.eq _

abbrev pre (u : U →ₗ[k] Q) (hu : h.Degree g 0 u) : (r.pre u hu).Mark where
  c := m.c
  f := m.f
  eq x := by
    change r.d (u _) = _
    rw [← hu.mark,m.eq]; rfl

end Mark
end Attach

namespace Labelled

open CategoryTheory

variable {C : Type 1} [SmallCategory C]
  {P : Type} [AddCommGroup P] [Module k P]
  {a : DGA k A} {g : Grade k P} {r : Attach a g} (E : Labelled C r) (m : r.Mark)

abbrev mark (X) : (E.tower.rel X).Mark := m.pre _ (E.degree X)

def act : E.V.Hom E.V where
  app X := (E.mark m X).act
  natural {X Y} u x := by
    induction x using Free.induction a.toSigned (E.gen.gr Y) with
    | base =>
      rw [E.tower.res_base, Attach.Mark.act_base, Attach.Mark.act_base,E.tower.res_base]
      rfl
    | gen =>
      rw [E.tower.res_gen, Attach.Mark.act_gen, Attach.Mark.act_gen,E.tower.res_gen]
      rw [(E.gen.degree u).mark]
    | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | mul _ _ hx hy => rw [map_mul,map_mul,map_mul,map_mul,hx,hy]

lemma act_base (X x) : (E.act m).app X (Free.base _ _ x) = Free.base _ _ (m.f x) :=
  (E.mark m X).act_base x

lemma act_gen (X x) :
    (E.act m).app X (Free.gen _ _ x) = Free.gen _ _ ((E.gen.gr X).mark m.c x) :=
  (E.mark m X).act_gen x

namespace Kernel

variable {E}

abbrev markK (S : E.Kernel) (m : r.Mark) : S.rel.Mark :=
  m.pre S.K.subtype _

end Kernel
end Labelled
end OAI.NumberTheory.Langlands.Hyper
